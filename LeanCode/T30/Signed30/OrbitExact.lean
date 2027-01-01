module
public import T30.Signed30.OrbitJoin
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Signed30.Orbit
open Thomson30
open scoped RealInnerProductSpace
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- Two strict radius-one Gram enclosures can meet only in neighbouring slots. -/
def meetZ (a b i j : I) := (gramInt a b - gramInt i j).natAbs < 2
instance (a b i j : I) : Decidable (meetZ a b i j) := by unfold meetZ; infer_instance

theorem close_all {d : Parameters} (hd : IsReference d) (i j : I) :
    |10^11 * ⟪X d i, X d j⟫ - (gramInt i j : ℝ)| < 1 := by
  by_cases he : i = j
  · subst j
    have hz : ∀ i, gramInt i i = 100000000000 := by decide +kernel
    rw [real_inner_self_eq_norm_sq,hd.2.1.1,hz]
    norm_num
  exact gram_close hd i j he

theorem hit {d : Parameters} (hd : IsReference d) {a b i j : I}
    (h : ⟪X d a, X d b⟫ = ⟪X d i, X d j⟫) : meetZ a b i j := by
  have t := abs_lt.mp (close_all hd a b)
  rw [h] at t
  have u := abs_lt.mp (close_all hd i j)
  have e : |(gramInt a b : ℝ) - (gramInt i j : ℝ)| < 2 := by rw [abs_lt]; constructor <;> linarith
  have f : |gramInt a b - gramInt i j| < 2 := by exact_mod_cast e
  rw [Int.abs_eq_natAbs] at f
  unfold meetZ
  exact_mod_cast f

theorem marker : ∃ t : I, ∀ i j : I, meetZ 0 t i j → ∃ g : G, perm g 0 = i :=
  by decide +kernel
theorem second : ∀ j, meetZ 0 1 0 j → 1 = j := by decide +kernel
theorem distinguish : ∀ i j, meetZ 0 i 0 j → meetZ 1 i 1 j → i = j := by decide +kernel

/-- Exactly the displayed permutations preserve the reference Gram matrix. -/
theorem exact_group {d : Parameters} (hd : IsReference d) (σ : I → I) :
    (∀ i j, ⟪X d (σ i), X d (σ j)⟫ = ⟪X d i, X d j⟫) ↔
      ∃ g : G, ∀ i, σ i = perm g i := by
  have hp (g : G) (i j : I) :
      ⟪X d (perm g i), X d (perm g j)⟫ = ⟪X d i, X d j⟫ := by
    rw [R.inner_ip,R.inner_ip,R.ip_perm g (R.x_perm d g i) (R.x_perm d g j)]
  constructor
  · intro h
    obtain ⟨t,mt⟩ := marker
    obtain ⟨g,hg⟩ := mt _ _ (hit hd (h 0 t).symm)
    have hperm : Function.Injective (perm g) := fun _ _ => R.label_perm g _ _
    have hs := (Finite.injective_iff_bijective.mp hperm).2
    have h1 : perm g 1 = σ 1 := by
      obtain ⟨j,hj⟩ := hs (σ 1)
      have e := (h 0 1).symm
      rw [←hg,←hj,hp] at e
      exact (congrArg (perm g) (second j (hit hd e))).trans hj
    refine ⟨g,fun i => ?_⟩
    obtain ⟨j,hj⟩ := hs (σ i)
    have e := (h 0 i).symm
    have f := (h 1 i).symm
    rw [←hg,←hj,hp] at e
    rw [←h1,←hj,hp] at f
    exact hj.symm.trans (congrArg (perm g) (distinguish i j (hit hd e) (hit hd f)).symm)
  · rintro ⟨g,r⟩ i j
    rw [r,r,hp]

theorem symmetry_of_isometry {d : Parameters} (hd : IsReference d) (σ : I → I)
    (Q : Point ≃ₗᵢ[ℝ] Point) (h : ∀ i, X d (σ i) = Q (X d i)) :
    ∃ g : G, ∀ i, σ i = perm g i :=
  (exact_group hd σ).mp (by intro i j; rw [h,h,Q.inner_map_map])
end Signed30.Orbit

-- The local theorem audit includes private lemmas.
