module
public import T30.R5.Packed

@[expose] public section
set_option autoImplicit false

/-!
# Several balls in one box

A box may use several relabelled copies of the centres, with weights `w`. Its data have only one matrix `c` and one number `t`:
`c` is the rounded weighted mean of the copies, and `t` the weighted mean of the squares of the radii minus the variance of the
copies. `mix` checks this with integers, `exteriorMix` is the conclusion: `t` is less than the square of the distance from `c`.
-/
namespace T30.Ball.Cert.Packed
noncomputable section
open scoped RealInnerProductSpace
open T30.Ball.NetGrams
set_option maxHeartbeats 1500000

/-- A copy of the centre `k` with its labels and its weight. -/
structure Copy where
  k : Fin 4
  l : Labels
  w : ℕ

def off (c : ℕ) (i j : I) (x : Copy) : ℤ := Int.sub (Int.ofNat (at40 (grams x.k) (pid (x.l.p i) (x.l.p j)))) (Int.ofNat (at40 c (pid i j)))
def weights (L : List Copy) : ℕ := (L.map fun x => x.w).sum
/-- variance and mean of the offsets for one pair -/
def spread (L : List Copy) (c : ℕ) (i j : I) : ℤ := (L.map fun x => Int.mul (Int.ofNat x.w) (Int.mul (off c i j x) (off c i j x))).sum
def drift (L : List Copy) (c : ℕ) (i j : I) : ℤ := (L.map fun x => Int.mul (Int.ofNat x.w) (off c i j x)).sum
def costMix (L : List Copy) (c : ℕ) (i j : I) : ℤ :=
  Int.add (spread L c i j) (Int.mul 400000000000 (Int.ofNat (Int.natAbs (drift L c i j))))
def totalMix (L : List Copy) (c : ℕ) : ℤ :=
  ((List.finRange 30).map fun i => ((List.finRange 30).map fun j => bif Nat.blt i.val j.val then costMix L c i j else 0).sum).sum

def mix (L : List Copy) (c t : ℕ) : Bool :=
  (L.all fun x => x.l.valid) &&
  ((List.finRange 30).all fun i => (List.finRange 30).all fun j => Nat.ble (at40 c (pid i j)) 200000000000) &&
  decide (Int.add (Int.ofNat (Nat.mul (Nat.mul t 100000000000) (weights L))) (totalMix L c) <
    Int.ofNat (Nat.mul (Nat.mul (weights L) radius) 100000000000))

theorem near_copy {d : Thomson30.Parameters} (net : HasNet d) (x : Copy) (v : x.l.valid = true)
    {Y : Config 30} (hy : Thomson30.IsConfiguration Y) (sy : Thomson30.Stationary Y)
    (le : Thomson30.E Y ≤ Thomson30.E (Thomson30.X d)) (far : ∀ i j, i < j → 0.53 ≤ ‖Y i - Y j‖)
    (neq : ¬ Thomson30.Congruent Y (Thomson30.X d)) :
    (radius : ℝ)/10^11 < pairSum fun i j => (⟪Y i, Y j⟫ - (entry (grams x.k) (x.l.p i) (x.l.p j) : ℝ)/10^11)^2 := by
  obtain ⟨Z,C,sep,T,R2,α,les,tube,big,small,e,⟨U,hU⟩,close⟩ := net
  have no : ¬ Net.Congruent Y Z := by
    rintro ⟨W,σ,h⟩
    exact neq ⟨U.trans W,σ,fun i => by rw [h i,hU]; rfl⟩
  have low : energy Y ≤ energy Z := by rw [public_energy,e]; exact le
  exact Net.box_near tube ⟨hy.2,hy.1⟩ sy low (fun i j ij => les.trans (far i j ij)) no (used x.k) (x.l.perm v)
    (fun i j => entry (grams x.k) (x.l.p i) (x.l.p j)) radius
    (fun i j ij => close x.k _ _ ((x.l.perm v).injective.ne ij.ne)) small (by decide) big

theorem off_cast (c : ℕ) (i j : I) (x : Copy) :
    ((off c i j x : ℤ) : ℝ) = (entry (grams x.k) (x.l.p i) (x.l.p j) : ℝ) - (entry c i j : ℝ) := by
  have h : off c i j x = entry (grams x.k) (x.l.p i) (x.l.p j) - entry c i j := by
    unfold off entry; change ((at40 _ _ : ℕ) : ℤ) - ((at40 _ _ : ℕ) : ℤ) = _; ring
  rw [h]; push_cast; ring

/-- The identity of the weighted mean for one pair. -/
theorem pair_mix (L : List Copy) (c : ℕ) (i j : I) (y : ℝ) :
    (L.map fun x => (x.w : ℝ) * (y - (entry (grams x.k) (x.l.p i) (x.l.p j) : ℝ)/10^11)^2).sum =
      (weights L : ℝ) * (y - (entry c i j : ℝ)/10^11)^2 - 2 * (y - (entry c i j : ℝ)/10^11) * ((drift L c i j : ℤ) : ℝ)/10^11
        + ((spread L c i j : ℤ) : ℝ)/10^22 := by
  induction L with
  | nil => simp [weights,drift,spread]
  | cons x L ih =>
    have a : weights (x :: L) = x.w + weights L := by simp [weights]
    have b : drift (x :: L) c i j = (x.w : ℤ) * off c i j x + drift L c i j := by
      simp only [drift,List.map_cons,List.sum_cons]; rfl
    have s : spread (x :: L) c i j = (x.w : ℤ) * (off c i j x * off c i j x) + spread L c i j := by
      simp only [spread,List.map_cons,List.sum_cons]; rfl
    rw [List.map_cons,List.sum_cons,ih,a,b,s]
    push_cast
    rw [off_cast]
    ring

theorem sum_total (L : List Copy) (c : ℕ) :
    ((totalMix L c : ℤ) : ℝ) = pairSum fun i j => ((costMix L c i j : ℤ) : ℝ) := by
  unfold totalMix pairSum
  rw [Fin.sum_univ_def,Int.cast_list_sum,List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  change ((List.sum _ : ℤ) : ℝ) = _
  rw [Fin.sum_univ_def,Int.cast_list_sum,List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  change (((bif Nat.blt i.val j.val then costMix L c i j else 0 : ℤ)) : ℝ) = _
  by_cases h : i < j
  · rw [if_pos h,show Nat.blt i.val j.val = true from Nat.ble_eq.mpr h]; rfl
  · rw [if_neg h,show Nat.blt i.val j.val = false from Bool.eq_false_iff.mpr fun q => h (Nat.ble_eq.mp q)]; norm_num

theorem exteriorMix {L : List Copy} {c t : ℕ} {d : Thomson30.Parameters} (net : HasNet d) (ok : mix L c t = true)
    {Y : Config 30} (hy : Thomson30.IsConfiguration Y) (sy : Thomson30.Stationary Y)
    (le : Thomson30.E Y ≤ Thomson30.E (Thomson30.X d)) (far : ∀ i j, i < j → 0.53 ≤ ‖Y i - Y j‖)
    (neq : ¬ Thomson30.Congruent Y (Thomson30.X d)) : t/(10:ℝ)^11 < dist c Y := by
  simp only [mix,Bool.and_eq_true] at ok
  obtain ⟨⟨vs,cs⟩,tot⟩ := ok
  have vs := List.all_eq_true.mp vs
  have tot := of_decide_eq_true tot
  have tot : ((t * 100000000000 * weights L : ℕ) : ℤ) + totalMix L c < ((weights L * radius * 100000000000 : ℕ) : ℤ) := tot
  have tot : (t : ℝ) * 100000000000 * weights L + ((totalMix L c : ℤ) : ℝ) < (weights L : ℝ) * radius * 100000000000 := by exact_mod_cast tot
  have unit : ∀ i, ‖Y i‖ = 1 := hy.1
  have bd : ∀ i j, |⟪Y i, Y j⟫ - (entry c i j : ℝ)/10^11| ≤ 2 := by
    intro i j
    have a := abs_real_inner_le_norm (Y i) (Y j)
    rw [unit,unit,mul_one] at a
    have q : at40 c (pid i j) ≤ 200000000000 := Nat.ble_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp cs i (List.mem_finRange i)) j (List.mem_finRange j))
    have q1 : (at40 c (pid i j) : ℝ) ≤ 200000000000 := by exact_mod_cast q
    have q0 : (0:ℝ) ≤ (at40 c (pid i j) : ℝ) := Nat.cast_nonneg _
    have e : (entry c i j : ℝ) = (at40 c (pid i j) : ℝ) - 100000000000 := by unfold entry; push_cast; ring
    rw [e]
    obtain ⟨a1,a2⟩ := abs_le.mp a
    rw [abs_le]
    constructor <;> linarith
  -- the sum over the copies
  have sums : ∀ M : List Copy, (∀ x ∈ M, x.l.valid = true) →
      (weights M : ℝ) * (radius/10^11) ≤ pairSum fun i j => (M.map fun x => (x.w : ℝ) * (⟪Y i, Y j⟫ - (entry (grams x.k) (x.l.p i) (x.l.p j) : ℝ)/10^11)^2).sum := by
    intro M
    induction M with
    | nil => intro _; simp [weights,pairSum]
    | cons x M ih =>
      intro hv
      have a : weights (x :: M) = x.w + weights M := by simp [weights]
      have n := (near_copy net x (hv x List.mem_cons_self) hy sy le far neq).le
      have r := ih fun z hz => hv z (List.mem_cons_of_mem _ hz)
      have s : (pairSum fun i j => ((x :: M).map fun x => (x.w : ℝ) * (⟪Y i, Y j⟫ - (entry (grams x.k) (x.l.p i) (x.l.p j) : ℝ)/10^11)^2).sum) =
          x.w * (pairSum fun i j => (⟪Y i, Y j⟫ - (entry (grams x.k) (x.l.p i) (x.l.p j) : ℝ)/10^11)^2) +
          pairSum fun i j => (M.map fun x => (x.w : ℝ) * (⟪Y i, Y j⟫ - (entry (grams x.k) (x.l.p i) (x.l.p j) : ℝ)/10^11)^2).sum := by
        rw [← pairSum_mul,← pairSum_add]
        exact pairSum_congr fun i j _ => by rw [List.map_cons,List.sum_cons]
      rw [s,a]; push_cast
      have := mul_le_mul_of_nonneg_left n (Nat.cast_nonneg (α := ℝ) x.w)
      linarith
  have key := sums L vs
  have up : (pairSum fun i j => (L.map fun x => (x.w : ℝ) * (⟪Y i, Y j⟫ - (entry (grams x.k) (x.l.p i) (x.l.p j) : ℝ)/10^11)^2).sum) ≤
      weights L * dist c Y + ((totalMix L c : ℤ) : ℝ)/10^22 := by
    rw [sum_total,dist,← pairSum_mul,div_eq_inv_mul,← pairSum_mul,← pairSum_add]
    refine pairSum_le fun i j _ => ?_
    rw [pair_mix L c]
    have b := bd i j
    have cc : ((costMix L c i j : ℤ) : ℝ) = ((spread L c i j : ℤ) : ℝ) + 400000000000 * |((drift L c i j : ℤ) : ℝ)| := by
      have h : costMix L c i j = spread L c i j + 400000000000 * |drift L c i j| := by rw [Int.abs_eq_natAbs]; rfl
      rw [h]; push_cast; ring
    rw [cc]
    have p : -(2 * (⟪Y i, Y j⟫ - (entry c i j : ℝ)/10^11) * ((drift L c i j : ℤ) : ℝ)) ≤ 4 * |((drift L c i j : ℤ) : ℝ)| := by
      have h := neg_abs_le ((⟪Y i, Y j⟫ - (entry c i j : ℝ)/10^11) * ((drift L c i j : ℤ) : ℝ))
      rw [abs_mul] at h
      have g := mul_le_mul_of_nonneg_right b (abs_nonneg ((drift L c i j : ℤ) : ℝ))
      linarith
    have e : (10:ℝ)^22 = 10^11 * 10^11 := by norm_num
    rw [e]
    have f : ∀ u v w : ℝ, -u ≤ 4 * w → -(u/10^11) + v/(10^11*10^11) ≤ (10^11*10^11 : ℝ)⁻¹ * (v + 400000000000 * w) := by
      intro u v w h
      rw [div_eq_mul_inv,div_eq_mul_inv]
      norm_num
      linarith
    have := f _ ((spread L c i j : ℤ) : ℝ) _ p
    linarith
  by_contra! no
  have w0 : (0:ℝ) ≤ weights L := Nat.cast_nonneg _
  have m := mul_le_mul_of_nonneg_left no w0
  have fin : (weights L : ℝ) * (radius/10^11) ≤ weights L * (t/10^11) + ((totalMix L c : ℤ) : ℝ)/10^22 := by linarith
  have e : (10:ℝ)^22 = 100000000000 * 100000000000 := by norm_num
  have e1 : (10:ℝ)^11 = 100000000000 := by norm_num
  rw [e,e1] at fin
  have g := mul_le_mul_of_nonneg_right fin (by norm_num : (0:ℝ) ≤ 100000000000 * 100000000000)
  have g1 : (weights L : ℝ) * (radius/100000000000) * (100000000000 * 100000000000) = weights L * radius * 100000000000 := by field_simp
  have g2 : ((weights L : ℝ) * (t/100000000000) + ((totalMix L c : ℤ) : ℝ)/(100000000000 * 100000000000)) * (100000000000 * 100000000000) =
      t * 100000000000 * weights L + ((totalMix L c : ℤ) : ℝ) := by field_simp
  rw [g1,g2] at g
  linarith
end
end T30.Ball.Cert.Packed
