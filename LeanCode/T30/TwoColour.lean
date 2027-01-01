module
public import T30.Harmonic
public import T30.FourLink

@[expose] public section
noncomputable section
namespace T30.Colour
open Finset CaseGeometry
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
variable {Y : Config} {i j : Label}
def marked (i j k : Label) := k = i ∨ k = j
instance (i j k : Label) : Decidable (marked i j k) := by unfold marked; infer_instance

def w (i j : Label) (p q z : ℝ) (a b : Label) :=
  if marked i j a then (if marked i j b then z else q) else (if marked i j b then q else p)

theorem one (hy : ∀ i, ‖Y i‖ = 1) (ij : i ≠ j) (l : ℕ)
    {p q z : ℝ} (hp : 0 < p) (hz : q^2 ≤ p*z) :
    -(28*p + 2*z)/2 ≤ T30.pairs (fun a b => w i j p q z a b * Zonal.P l ⟪Y a, Y b⟫) := by
  let f := fun a b => w i j p q z a b * Zonal.P l ⟪Y a,Y b⟫
  let u := fun a => if marked i j a then q else p
  let v := fun a => if marked i j a then (1:ℝ) else 0
  have E : p * (∑ a, ∑ b, f a b) =
      (∑ a, ∑ b, u a * u b * Zonal.P l ⟪Y a,Y b⟫) +
      (p*z-q^2) * (∑ a, ∑ b, v a * v b * Zonal.P l ⟪Y a,Y b⟫) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases h : marked i j a <;> by_cases k : marked i j b <;>
      simp only [u,v,f,w,h,k,if_true,if_false] <;> ring
  have g : 0 ≤ ∑ a, ∑ b, f a b := by
    apply nonneg_of_mul_nonneg_right _ hp
    rw [E]
    exact add_nonneg (zonal_weights u hy l) (mul_nonneg (sub_nonneg.mpr hz) (zonal_weights v hy l))
  have sym (a b) : f a b = f b a := by
    unfold f
    rw [real_inner_comm (Y a) (Y b)]
    by_cases h : marked i j a <;> by_cases k : marked i j b <;> simp [w,h,k]
  have diag (a) : f a a = p + (if a = i then z-p else 0) + (if a = j then z-p else 0) := by
    simp only [f,real_inner_self_eq_norm_sq,hy,one_pow,Zonal.P_one,mul_one,w,marked]
    by_cases ai : a = i
    · subst a; simp [ij]
    by_cases aj : a = j <;> simp [ai,aj,ij.symm]
  rw [sum_eq_diag_pairs _ sym] at g
  have d : ∑ a, f a a = 28*p+2*z := by
    simp [diag,sum_add_distrib,Label];ring
  rw [d] at g
  change _ ≤ T30.pairs f
  linarith

def around (A : Faceted Y) (i : Label) :=
  (Faceted.pairs \ A.edges).filter fun e => e.1 = i ∨ e.2 = i

theorem mem_out {A : Faceted Y} {a b : Label} :
    (a,b) ∈ (Faceted.pairs \ A.edges) ↔ a < b ∧ ¬ A.Edge a b := by
  simp [Faceted.pairs, Faceted.edges, Faceted.Edge];tauto

theorem around_card (A : Faceted Y) (d : (A.neighbors i).card = 4) :
    (around A i).card = 25 := by
  let S := (univ : Finset Label) \ insert i (A.neighbors i)
  have ni : i ∉ A.neighbors i := fun h => Faceted.Edge.ne ((A.neighbor_iff ..).mp h) rfl
  have cs : S.card = 25 := by simp [S,card_sdiff_of_subset,ni,d,Label]
  have ok {a} : a ∈ S ↔ a ≠ i ∧ ¬ A.Edge i a := by simp [S,A.neighbor_iff,Faceted.Edge]
  let key := fun e : Label × Label => if e.1 = i then e.2 else e.1
  have mk {a b} (h : (a,b) ∈ around A i) : key (a,b) ∈ S ∧
      (a,b) = (min i (key (a,b)), max i (key (a,b))) := by
    obtain ⟨m,ab⟩ := mem_filter.mp h
    obtain ⟨lt,nn⟩ := mem_out.mp m
    rw [ok]
    change a = i ∨ b = i at ab
    rcases ab with rfl|rfl
    · simp [key,lt.ne',nn,min_eq_left lt.le,max_eq_right lt.le]
    · have rev : ¬ A.Edge b a := fun e => nn e.rev
      simp [key,lt.ne,rev,min_eq_right lt.le,max_eq_left lt.le]
  rw [← cs]
  refine card_bij (fun e _ => key e) (fun ⟨a,b⟩ h => (mk h).1) ?_ ?_
  · intro ⟨a,b⟩ h ⟨c,d⟩ k e
    exact (mk h).2.trans (by rw [e];exact (mk k).2.symm)
  · intro a ha
    obtain ⟨hi,he⟩ := ok.mp ha
    rcases hi.lt_or_gt with lt|lt
    · exact ⟨(a,i),mem_filter.mpr ⟨mem_out.mpr ⟨lt,fun e => he e.rev⟩,Or.inr rfl⟩,by simp [key,hi]⟩
    · exact ⟨(i,a),mem_filter.mpr ⟨mem_out.mpr ⟨lt,he⟩,Or.inl rfl⟩,by simp [key]⟩

theorem outside (A : Faceted Y) (ij : A.Edge i j) (di : (A.neighbors i).card = 4)
    (dj : (A.neighbors j).card = 4) (ct : (Faceted.pairs \ A.edges).card = 351)
    (G : Label → Label → ℝ) (m c : ℝ)
    (mixed : ∀ a b, a < b → ¬ A.Edge a b → (marked i j a ∨ marked i j b) → m ≤ G a b)
    (plain : ∀ a b, a < b → ¬ A.Edge a b → ¬ (marked i j a ∨ marked i j b) → c ≤ G a b) :
    301*c + 50*m ≤ ∑ e ∈ Faceted.pairs \ A.edges, G e.1 e.2 := by
  have dis : Disjoint (around A i) (around A j) := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ h k
    obtain ⟨h0,h1⟩ := mem_filter.mp h
    have h2 := (mem_filter.mp k).2
    have hn := (mem_out.mp h0).2
    change a = i ∨ b = i at h1
    change a = j ∨ b = j at h2
    rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl
    · exact ij.ne rfl
    · exact hn ij
    · exact hn ij.rev
    · exact ij.ne rfl
  let S := around A i ∪ around A j
  have sub : S ⊆ Faceted.pairs \ A.edges := union_subset (filter_subset _ _) (filter_subset _ _)
  have card : S.card = 50 := by rw [show S = _ from rfl,card_union_of_disjoint dis,around_card A di,around_card A dj]
  have h : ((Faceted.pairs \ A.edges) \ S).card = 301 := by rw [card_sdiff_of_subset sub,ct,card]
  rw [← sum_sdiff sub]
  have e : ∑ _ ∈ S, m = 50*m := by rw [sum_const,card,nsmul_eq_mul];norm_num
  have f : ∑ _ ∈ (Faceted.pairs \ A.edges) \ S, c = 301*c := by rw [sum_const,h,nsmul_eq_mul];norm_num
  rw [← e,← f]
  apply add_le_add
  · apply sum_le_sum
    rintro ⟨a,b⟩ t
    obtain ⟨u,v⟩ := mem_sdiff.mp t
    obtain ⟨lt,he⟩ := mem_out.mp u
    apply plain _ _ lt he
    simp only [S,around,mem_union,mem_filter,u,marked] at v ⊢
    tauto
  · apply sum_le_sum
    rintro ⟨a,b⟩ t
    obtain ⟨lt,he⟩ := mem_out.mp (sub t)
    apply mixed _ _ lt he
    simp only [S,around,mem_union,mem_filter,marked] at t ⊢
    tauto
end T30.Colour
