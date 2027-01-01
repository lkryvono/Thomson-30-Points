module
public import T30.Signed30.OrbitReal

@[expose] public section
set_option autoImplicit false
/-! Reduction by signed permutations. The sole coordinate suppressed to fix a
rotation about the third axis, if any, is recovered by the torque identity. -/
namespace Signed30.Orbit.R
open Thomson30 Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

theorem signs : ∀ g k, sign g k = 1 ∨ sign g k = -1 := by decide +kernel
theorem action : ∀ g i k, code (perm g i) k = code i (axes g k) ∧
    (code i (axes g k) = 14+1 ∨ neg (perm g i) k =
      if sign g k = -1 then !neg i (axes g k) else neg i (axes g k)) := by decide +kernel
theorem label_perm : ∀ g i j, perm g i = perm g j → i = j := by decide +kernel
theorem axis_perm : ∀ g k l, axes g k = axes g l → k = l := by decide +kernel
theorem sampled : ∀ i k, (∃ a : A, ∃ g, perm g (sample a).1 = i ∧ axes g k = (sample a).2) ∨
    code i k = 14 ∨ (∃ g, perm g i = i ∧ axes g k = k ∧ sign g k = -1) ∨
    (gap i = true ∧ k = 1) := by decide +kernel
theorem fixed : ∀ i, ∃ k, code i k = 14 := by decide +kernel
theorem swap_fixed : ∀ i k l, code i k = 14 → code i l = 14 →
    ∃ g, perm g i = i ∧ axes g k = l := by decide +kernel
theorem gauge : ∀ i, gap i = true → code i 0 = 14 ∧ code i 1 = 14+1 := by decide +kernel
theorem common : ∀ i j, gap i = true → gap j = true →
    ∃ g, perm g i = j ∧ axes g 0 = 0 ∧ axes g 1 = 1 ∧ sign g 0 = sign g 1 := by decide +kernel

def sg (g : G) (k : K) := (sign g k : ℝ)
theorem pair (g : G) (k : K) (u v : ℝ) : sg g k * u * (sg g k * v) = u * v := by
  rcases signs g k with h|h <;> simp [sg,h]

theorem ip_perm (g : G) {u v u' v' : K → ℝ}
    (hu : ∀ k, u' k = sg g k * u (axes g k)) (hv : ∀ k, v' k = sg g k * v (axes g k)) :
    ip u' v' = ip u v := by
  have h : Function.Injective (axes g) := fun _ _ => axis_perm g _ _
  simp only [ip,hu,hv,pair]
  exact Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h))
    (fun k => u k * v k)

theorem inv_perm (g : G) {u u' : K → ℝ}
    (hu : ∀ k, u' k = sg g k * u (axes g k)) : inv u' = inv u := by
  rw [inv,ip_perm g hu hu]; rfl

theorem raw_perm (d : Parameters) (g : G) (i : I) (k : K) :
    raw d (perm g i) k = sg g k * raw d i (axes g k) := by
  obtain ⟨eq,h⟩ := action g i k
  rw [raw_apply,raw_apply,eq]
  rcases h with z|s
  · rw [z]; norm_num [pick]
  · rw [s]
    rcases signs g k with h|h <;> cases hn : neg i (axes g k) <;> norm_num [sg,h]

theorem x_perm (d : Parameters) (g : G) (i : I) (k : K) :
    X d (perm g i) k = sg g k * X d i (axes g k) := by
  change ‖raw d (perm g i)‖⁻¹ * raw d (perm g i) k = sg g k * (‖raw d i‖⁻¹ * raw d i (axes g k))
  rw [raw_perm,← inv_norm,← inv_norm,inv_perm g (raw_perm d g i)]
  ring

theorem row_perm (d : Parameters) (g : G) (i : I) (k : K) :
    row d (perm g i) k = sg g k * row d i (axes g k) := by
  have h : Function.Injective (perm g) := fun _ _ => label_perm g _ _
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h)
  let t := fun j => if perm g i = j then 0 else f d (perm g i) j k
  refine (Equiv.sum_comp e t).symm.trans ?_
  rw [row,mul_sum]
  apply sum_congr rfl
  intro j _
  change (if perm g i = perm g j then _ else f _ _ (perm g j) _) = _
  have he (l : K) : dif (X d (perm g i)) (X d (perm g j)) l =
      sg g l * dif (X d i) (X d j) (axes g l) := by simp only [dif,x_perm,mul_sub]
  simp only [h.eq_iff]
  split
  · simp
  · rw [f,f,q_eq,q_eq,inv_perm g he,ip_perm g (x_perm d g i) (x_perm d g j),x_perm,x_perm]
    ring

theorem torque (d : Parameters) :
    (∑ i, (X d i 0 * row d i 1 - X d i 1 * row d i 0)) = 0 := by
  let t (i j : I) := X d i 0 * f d i j 1 - X d i 1 * f d i j 0
  have h (i j : I) : t i j = -t j i := by
    unfold t f q
    rw [norm_sub_rev (X d j) (X d i)]
    ring
  have he (i : I) : X d i 0 * row d i 1 - X d i 1 * row d i 0 = ∑ j, t i j := by
    rw [row,row,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    split
    · subst j; have := h i i; simp only [mul_zero,sub_zero]; linarith
    · rfl
  simp only [he]
  have z : (∑ i, ∑ j, t i j) = -(∑ i, ∑ j, t i j) := by
    conv => lhs; rw [sum_comm]
    simp only [←sum_neg_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h _ _
  linarith

theorem nz {d : Parameters} (hd : IsConfiguration (X d)) {i : I} {l : K}
    (hl : code i l = 14) : X d i l ≠ 0 := by
  have hn : raw d i ≠ 0 := by
    intro ez
    have := hd.1 i
    simp [X,ez] at this
  change ‖raw d i‖⁻¹ * raw d i l ≠ 0
  refine mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hn)) ?_
  rw [raw_apply,hl]
  split <;> norm_num [pick]

theorem complete {d : Parameters} (hd : IsConfiguration (X d)) :
    Stationary (X d) ↔ F d = 0 := by
  rw [stationary_iff]
  constructor
  · intro h
    exact funext fun a => h _ _
  intro h
  have local_zero (i : I) (hg : gap i = true → row d i 1 = 0) : ∀ k, row d i k = 0 := by
    have van (k : K) (hk : code i k ≠ 14) : row d i k = 0 := by
      rcases sampled i k with ⟨a,g,hi,hl⟩ | he | ⟨g,hi,hl,hs⟩ | ⟨hi,rfl⟩
      · rw [← hi,row_perm,hl,show row d (sample a).1 (sample a).2 = 0 from congrFun h a,mul_zero]
      · exact (hk he).elim
      · have z := row_perm d g i k
        simp only [hi,hl,sg,hs,Int.cast_neg,Int.cast_one] at z
        linarith
      · exact hg hi
    have prod (l : K) (hl : code i l = 14) : row d i l = 0 := by
      have same (k : K) (hk : code i k = 14) :
          X d i k * row d i k = X d i l * row d i l := by
        obtain ⟨g,hi,he⟩ := swap_fixed i k l hk hl
        have e := x_perm d g i k
        have f := row_perm d g i k
        rw [hi,he] at e f
        rw [e,f,pair]
      let S := univ.filter (fun k => code i k = 14)
      have hs : 0 < S.card := card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
      have z : (S.card : ℝ) * (X d i l * row d i l) = 0 := by
        rw [← nsmul_eq_mul,← sum_const]
        calc
          _ = ∑ k ∈ S, X d i k * row d i k := sum_congr rfl fun k hk => (same k (mem_filter.mp hk).2).symm
          _ = ∑ k, X d i k * row d i k :=
            sum_subset (subset_univ _) fun k hk hn => by
              rw [van k (fun he => hn (mem_filter.mpr ⟨hk,he⟩)),mul_zero]
          _ = 0 := row_tangent hd i
      exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by positivity))).resolve_left (nz hd hl)
    intro k
    exact (eq_or_ne (code i k) 14).elim (prod k) (van k)
  intro i
  apply local_zero i
  intro hi
  let S := univ.filter (fun j => gap j = true)
  have hs : 0 < S.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have z : (S.card : ℝ) * (X d i 0 * row d i 1 - X d i 1 * row d i 0) = 0 := by
    rw [← nsmul_eq_mul,← sum_const]
    calc
      _ = ∑ j ∈ S, (X d j 0 * row d j 1 - X d j 1 * row d j 0) := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨g,he,h0,h1,hsig⟩ := common i j hi (mem_filter.mp hj).2
        have sg01 : sg g 0 = sg g 1 := by rw [sg,sg,hsig]
        rw [←he,x_perm,x_perm,row_perm,row_perm,h0,h1,sg01,pair,pair]
      _ = ∑ j, (X d j 0 * row d j 1 - X d j 1 * row d j 0) :=
        sum_subset (subset_univ _) fun j hj hn => by
          have hj' := local_zero j fun he => (hn (mem_filter.mpr ⟨hj,he⟩)).elim
          rw [hj',hj',mul_zero,mul_zero,sub_zero]
      _ = 0 := torque d
  have hv : X d i 1 = 0 := by
    change ‖raw d i‖⁻¹ * raw d i 1 = 0
    rw [raw_apply,(gauge i hi).2]
    norm_num [pick]
  rw [hv,zero_mul,sub_zero] at z
  exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by positivity))).resolve_left (nz hd (gauge i hi).1)
end
end Signed30.Orbit.R

-- The local theorem audit includes private lemmas.
