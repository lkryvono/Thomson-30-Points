module
public import T30.TwoColour
public import T30.WideData
public import T30.FourPatch
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace T30.Colour
open Finset CaseGeometry Wide
open scoped RealInnerProductSpace
variable {Y : Config} {i j : Label}
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
def cf (s : List ℤ) (l : ℕ) := (s.getD (l+1) 0 : ℝ)
def row (i j : Label) (Y : Config) (l : ℕ) (a b : Label) :=
  w i j (cf plain l) (cf mix l) (cf both l) a b * Zonal.P (l+1) ⟪Y a,Y b⟫
def D (i j : Label) (Y : Config) (a b : Label) :=
  (∑ l ∈ range 23, row i j Y l a b) / scale
def fee (i j : Label) (Y : Config) (a b : Label) := (chord Y a b)⁻¹ - D i j Y a b
def charge : ℝ := (28 * (Two.sumI plain.tail : ℝ) + 2 * (Two.sumI both.tail : ℝ)) / 2 / scale
def floorPay := (301 * (plain.headD 0 : ℝ) + 50 * (mix.headD 0 : ℝ)) / scale

theorem scalar (s : List ℤ) (hs : s.length = 24) (r : ℝ) :
    Two.serD 0 s (1-r^2/2) = s.headD 0 + ∑ l ∈ range 23, cf s l * Zonal.P (l+1) (1-r^2/2) := by
  cases s with
  | nil => simp at hs
  | cons h t =>
    rw [Two.serD,hs,sum_range_succ']
    simp only [List.getD_cons_zero, Zonal.P, show Zonal.D 0 0 (1-r^2/2) = 1 from P_zero _,mul_one,List.headD_cons]
    rw [add_comm]; rfl

theorem diagSum (s : List ℤ) (hs : s.length = 24) :
    ∑ l ∈ range 23, cf s l = (Two.sumI s.tail : ℝ) := by
  cases s with
  | nil => simp at hs
  | cons a t =>
    have h : t.length = 23 := by simpa using hs
    rw [Two.sumI_eq,List.tail_cons,h]
    simp [cf]

theorem total (hy : admissible Y) (ij : i ≠ j) :
    -charge + ∑ e ∈ Faceted.pairs, fee i j Y e.1 e.2 ≤ energy Y := by
  have t : ∑ l ∈ range 23, -(28*cf plain l + 2*cf both l)/2 ≤
      ∑ l ∈ range 23, T30.pairs (row i j Y l) := by
    refine sum_le_sum fun l hl => one hy.2 ij _ ?_ ?_
    · unfold cf; exact_mod_cast (matrices ⟨l,mem_range.mp hl⟩).1
    · unfold cf; exact_mod_cast (matrices ⟨l,mem_range.mp hl⟩).2
  rw [← sum_div,sum_neg_distrib,sum_add_distrib,← mul_sum,← mul_sum,
      diagSum plain rfl,diagSum both rfl,← pairs_sum] at t
  have sp : (0:ℝ) < scale := by norm_num [scale]
  have k := div_le_div_of_nonneg_right t sp.le
  rw [neg_div,neg_div,div_eq_inv_mul (T30.pairs _) _,← pairs_mul] at k
  have d : -charge ≤ T30.pairs (D i j Y) := by
    change -charge ≤ T30.pairs (fun a b => (∑ l ∈ range 23, row i j Y l a b) / scale)
    simpa only [div_eq_inv_mul,charge] using k
  refine (add_le_add d le_rfl).trans_eq ?_
  have h : ∑ e ∈ Faceted.pairs, fee i j Y e.1 e.2 = T30.pairs (fee i j Y) := by
    simp only [Faceted.pairs,sum_filter,Fintype.sum_prod_type,T30.pairs]
  rw [h,← pairs_add,energy_eq_pairs]
  congr 1
  funext a b
  simp [fee,chord]

theorem residual (hy : admissible Y) (A : Faceted Y) (cap : Cap Y 0.837)
    (fac : faces A.mask ⊆ A.tiles) (con : ∀ a b, a ≠ b → chord Y a b ≤ 0.869 → A.Edge a b)
    (ij : A.Edge i j) (di : (A.neighbors i).card = 4) (dj : (A.neighbors j).card = 4) :
    floorPay - charge + ∑ e ∈ A.edges, fee i j Y e.1 e.2 ≤ energy Y := by
  have bound (s : List ℤ) (hs : s.length = 24)
      (fl : ∀ {r : ℝ}, 0.869 < r → r ≤ 2 → Two.serD 0 s (1-r^2/2)/scale < r⁻¹)
      (a b : Label) (ab : a < b) (ne : ¬ A.Edge a b)
      (k : ∀ l, w i j (cf plain l) (cf mix l) (cf both l) a b = cf s l) :
      (s.headD 0 : ℝ)/scale ≤ fee i j Y a b := by
    have h := fl (lt_of_not_ge (fun e => ne (con _ _ ab.ne e))) (Two.chord_le hy.2 a b)
    rw [scalar s hs,add_div] at h
    simp only [fee,D,row,k,inner_eq_chord hy.2,chord] at *
    linarith
  have out := outside A ij di dj (A.counts hy (by norm_num) cap fac).2.2.2.1 (fee i j Y)
    ((mix.headD 0 : ℝ)/scale) ((plain.headD 0 : ℝ)/scale) (by
      intro a b ab ne h
      refine bound mix rfl @mix_floor a b ab ne fun l => ?_
      have z : ¬ (marked i j a ∧ marked i j b) := by
        rintro ⟨ha,hb⟩
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
        · exact ab.ne rfl
        · exact ne ij
        · exact ne ij.rev
        · exact ab.ne rfl
      unfold w
      split_ifs <;> tauto) (by
      intro a b ab ne h
      refine bound plain rfl @plain_floor a b ab ne fun l => ?_
      simp [w,not_or.mp h |>.1,not_or.mp h |>.2])
  have t := total hy ij.ne
  rw [← sum_sdiff (show A.edges ⊆ Faceted.pairs from filter_subset _ _)] at t
  unfold floorPay
  rw [add_div]
  simp only [mul_div_assoc] at out ⊢
  linarith

end T30.Colour
