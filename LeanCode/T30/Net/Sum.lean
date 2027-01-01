module
public import T30.Net.S
public import T30.R5.P3

@[expose] public section

/-! Sums over pairs for `n` points, and the big matrix of order `9 n` or `9 n + 1`. -/

namespace Net
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option Elab.async false
open Finset T30.Ball T30.Ball.Cert CAP CAP.BallPSD
open scoped RealInnerProductSpace
variable {n : ℕ}

theorem full_split (B : Fin n → Fin n → ℝ) : ∑ i, ∑ j, B i j = ∑ i, B i i + pairSum fun i j => B i j + B j i := by
  have a : pairSum (fun i j => B j i) = ∑ i, ∑ j, if j < i then B i j else 0 := by rw [pairSum, sum_comm]
  rw [pairSum_add, a, pairSum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => _) (mem_univ i), if_neg (lt_irrefl i),
    add_zero, zero_add]
  refine congrArg _ (sum_congr rfl fun j hj => ?_)
  rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with c | c
  · rw [if_neg c.not_gt, if_pos c, zero_add]
  · rw [if_pos c, if_neg c.not_gt, add_zero]

theorem pairSum_one (W : Fin n → ℝ) : pairSum (fun i j => W i + W j) = (n - 1) * ∑ i, W i := by
  have := full_split fun i _ => W i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [← mul_sum] at this
  linarith

theorem pairSum_prod (f g : Fin n → ℝ) : pairSum (fun i j => f i * g j + f j * g i) = (∑ i, f i) * (∑ i, g i) - ∑ i, f i * g i := by
  have := full_split fun i j => f i * g j
  rw [← sum_mul_sum] at this
  linarith

theorem pairSum_sum (f : ℕ → Fin n → Fin n → ℝ) (r : ℕ) :
    pairSum (fun i j => ∑ a ∈ range r, f a i j) = ∑ a ∈ range r, pairSum (f a) := by
  simp only [pairSum]
  rw [show ∑ a ∈ range r, ∑ i, ∑ j, (if i < j then f a i j else 0) = ∑ i, ∑ a ∈ range r, ∑ j, (if i < j then f a i j else 0) from sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [show ∑ a ∈ range r, ∑ j, (if i < j then f a i j else 0) = ∑ j, ∑ a ∈ range r, (if i < j then f a i j else 0) from sum_comm]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · exact sum_const_zero.symm

theorem pairSum_dt (C : Fin n → V3 ℝ) : 2 * pairSum (fun i j => dt (C i) (C j)) =
    ((∑ i, (C i).x) ^ 2 + (∑ i, (C i).y) ^ 2 + (∑ i, (C i).z) ^ 2) - ∑ i, nn (C i) := by
  have a := pairSum_prod (fun i => (C i).x) fun i => (C i).x
  have b := pairSum_prod (fun i => (C i).y) fun i => (C i).y
  have c := pairSum_prod (fun i => (C i).z) fun i => (C i).z
  have e : 2 * pairSum (fun i j => dt (C i) (C j)) = pairSum (fun i j => (C i).x * (C j).x + (C j).x * (C i).x) +
      pairSum (fun i j => (C i).y * (C j).y + (C j).y * (C i).y) + pairSum (fun i j => (C i).z * (C j).z + (C j).z * (C i).z) := by
    rw [← pairSum_add, ← pairSum_add, ← pairSum_mul]
    refine pairSum_congr fun i j _ => ?_
    unfold dt
    ring
  have f : ∑ i, nn (C i) = ∑ i, (C i).x * (C i).x + ∑ i, (C i).y * (C i).y + ∑ i, (C i).z * (C i).z := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold nn
    ring
  rw [e, a, b, c, f]
  ring

theorem one_split (P : Fin n → ℝ) (H : Fin n → ℝ) (Zl Zr : Fin n → Fin n → ℝ)
    (h : ∀ i, H i = P i + ∑ j : Fin n, if i < j then Zl i j else if j < i then Zr j i else 0) :
    ∑ i, H i = ∑ i, P i + (pairSum Zl + pairSum Zr) := by
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib, full_split, ← pairSum_add]
  have z : ∑ i : Fin n, (if i < i then Zl i i else if i < i then Zr i i else 0) = 0 :=
    sum_eq_zero fun i _ => by rw [if_neg (lt_irrefl i), if_neg (lt_irrefl i)]
  rw [z, zero_add]
  refine congrArg _ (pairSum_congr fun i j hij => ?_)
  rw [if_pos hij, if_neg hij.not_gt, if_pos hij]

theorem pairSum_nonneg {f : Fin n → Fin n → ℝ} (h : ∀ i j, i < j → 0 ≤ f i j) : 0 ≤ pairSum f :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> [exact h i j ‹_›; exact le_rfl]

/-- The half form of the big matrix. -/
def half (E : ℕ → ℕ → ℝ) (F : Fin n → ℕ → ℝ) : ℝ :=
  pairSum (fun i j => ∑ a ∈ range 9, ∑ b ∈ range 9, F i a * E (a + 9 * i) (b + 9 * j) * F j b)
    + ∑ i : Fin n, ∑ a ∈ range 9, ∑ b ∈ range (9 - a), F i a * E (a + 9 * i) (a + b + 9 * i) * F i (a + b)

theorem sg_symm (E : ℕ → ℕ → ℝ) (s t : ℕ) : sg E s t = sg E t s := by
  unfold sg
  rcases lt_trichotomy s t with c | c | c
  · rw [if_neg c.ne, if_pos c, if_neg c.ne', if_neg c.not_gt]
  · rw [c]
  · rw [if_neg c.ne', if_neg c.not_gt, if_neg c.ne, if_pos c]

/-- The block form of the quadratic form. -/
theorem form_half (E : ℕ → ℕ → ℝ) (F : Fin n → ℕ → ℝ) :
    ∑ s : Fin (n * 9), ∑ t : Fin (n * 9), F (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 * sg E s t *
      F (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 = 2 * half E F := by
  let e : Fin n × Fin 9 ≃ Fin (n * 9) := finProdFinEquiv
  have r : ∑ s : Fin (n * 9), ∑ t : Fin (n * 9), F (e.symm s).1 (e.symm s).2 * sg E s t * F (e.symm t).1 (e.symm t).2 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 9, ∑ b : Fin 9, F i (a : ℕ) * sg E ((a : ℕ) + 9 * (i : ℕ)) ((b : ℕ) + 9 * (j : ℕ)) * F j (b : ℕ) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [eq_comm, sum_comm, eq_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  refine r.trans ?_
  generalize hB : (fun i j : Fin n => ∑ a : Fin 9, ∑ b : Fin 9, F i (a : ℕ) * sg E ((a : ℕ) + 9 * (i : ℕ)) ((b : ℕ) + 9 * (j : ℕ)) * F j (b : ℕ)) = B
  have hB : ∀ i j : Fin n, ∑ a : Fin 9, ∑ b : Fin 9, F i (a : ℕ) * sg E ((a : ℕ) + 9 * (i : ℕ)) ((b : ℕ) + 9 * (j : ℕ)) * F j (b : ℕ) = B i j :=
    fun i j => by rw [← hB]
  simp_rw [hB]
  have sy : ∀ i j, B i j = B j i := by
    intro i j
    rw [← hB, ← hB, sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [sg_symm]; ring
  have sp : ∑ i, ∑ j, B i j = 2 * pairSum B + ∑ i, B i i := by
    rw [full_split, add_comm, ← pairSum_mul]
    exact congrArg (· + _) (pairSum_congr fun i j _ => by rw [sy j i]; ring)
  have dg : ∑ i, B i i = 2 * ∑ i : Fin n, ∑ a ∈ range 9, ∑ b ∈ range (9 - a), F i a * E (a + 9 * i) (a + b + 9 * i) * F i (a + b) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [← hB, tri_expand E i (F i)]
  have of : pairSum B = pairSum fun i j => ∑ a ∈ range 9, ∑ b ∈ range 9, F i a * E (a + 9 * i) (b + 9 * j) * F j b := by
    refine pairSum_congr fun i j hij => ?_
    rw [← hB, Fin.sum_univ_eq_sum_range (fun a => ∑ b : Fin 9, F i a * sg E (a + 9 * i) ((b : ℕ) + 9 * j) * F j b) 9]
    refine sum_congr rfl fun a ha => ?_
    rw [Fin.sum_univ_eq_sum_range (fun b => F i a * sg E (a + 9 * i) (b + 9 * j) * F j b) 9]
    refine sum_congr rfl fun b _ => ?_
    have h1 := mem_range.mp ha
    have h2 := Fin.lt_def.mp hij
    rw [sg, if_neg (by omega), if_pos (by omega)]
  rw [sp, dg, of, half]
  ring

theorem gram_sg {P : Params} (rows : ℕ) (s t : Fin P.n) :
    ((CAP.BallPSD.gram P rows).map (Int.cast : ℤ → ℝ)) s t = sg (fun s t => (dataEntry P rows s t : ℝ)) s t := by
  rw [Matrix.map_apply, CAP.BallPSD.gram, sg]
  simp only [Fin.ext_iff, Fin.lt_def]
  split_ifs with h1 h2
  · push_cast; rfl
  · rfl
  · rfl

/-- Without the feature `1`. -/
theorem psd_zero {P : Params} {rows cols : ℕ} (h : check P rows cols = true) (hn : P.n = 9 * n) (F : Fin n → ℕ → ℝ) :
    0 ≤ half (fun s t => (dataEntry P rows s t : ℝ)) F := by
  have q := quad_nonneg _ (check_sound P rows cols h)
  simp only [gram_sg] at q
  generalize (fun s t => (dataEntry P rows s t : ℝ)) = E at q ⊢
  generalize P.n = N at q hn
  rw [mul_comm] at hn
  subst hn
  have := q fun s => F (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
  rw [form_half] at this
  linarith

/-- With the feature `1` in the last place. -/
theorem psd_one {P : Params} {rows cols : ℕ} (h : check P rows cols = true) (hn : P.n = 9 * n + 1) (F : Fin n → ℕ → ℝ) :
    0 ≤ half (fun s t => (dataEntry P rows s t : ℝ)) F +
      ∑ i : Fin n, ∑ a ∈ range 9, (dataEntry P rows (9 * i + a) (9 * n) : ℝ) * F i a + (dataEntry P rows (9 * n) (9 * n) : ℝ) := by
  have q := quad_nonneg _ (check_sound P rows cols h)
  simp only [gram_sg] at q
  generalize hE : (fun s t => (dataEntry P rows s t : ℝ)) = E at q ⊢
  have hE : ∀ s t, (dataEntry P rows s t : ℝ) = E s t := fun s t => by rw [← hE]
  simp only [hE]
  clear hE
  generalize P.n = N at q hn
  rw [mul_comm] at hn
  subst hn
  let G : Fin (n * 9) → ℝ := fun s => F (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
  have := q (Fin.snoc (α := fun _ => ℝ) G 1)
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, sum_add_distrib, one_mul, mul_one] at this
  rw [show ∑ s : Fin (n * 9), ∑ t : Fin (n * 9), G s * sg E s t * G t = _ from form_half E F] at this
  have a : ∑ s : Fin (n * 9), G s * sg E s (n * 9) = ∑ i : Fin n, ∑ a ∈ range 9, E (9 * i + a) (9 * n) * F i a := by
    rw [← Equiv.sum_comp (finProdFinEquiv : Fin n × Fin 9 ≃ Fin (n * 9)), Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun a => E (9 * i + a) (9 * n) * F i a) 9]
    refine sum_congr rfl fun a _ => ?_
    have hv : ((finProdFinEquiv (i, a) : Fin (n * 9)) : ℕ) = 9 * i + a := by rw [finProdFinEquiv_apply_val]; exact add_comm _ _
    have hi := i.isLt
    have ha := a.isLt
    simp only [G, Equiv.symm_apply_apply]
    rw [hv, sg, if_neg (by omega), if_pos (by omega), mul_comm n 9]
    ring
  have b : ∑ t : Fin (n * 9), sg E (n * 9) t * G t = ∑ i : Fin n, ∑ a ∈ range 9, E (9 * i + a) (9 * n) * F i a := by
    rw [← a]
    exact sum_congr rfl fun s _ => by rw [sg_symm]; ring
  have c : sg E (n * 9) (n * 9) = 2 * E (9 * n) (9 * n) := by rw [sg, if_pos rfl, mul_comm n 9]
  rw [a, b, c] at this
  linarith

end Net
