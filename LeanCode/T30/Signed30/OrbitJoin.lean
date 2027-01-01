module
public import T30.Signed30.OrbitNet
public import T30.Net.Nearest

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Signed30.Orbit
open Thomson30
open scoped RealInnerProductSpace
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- Composition of the displayed signed coordinate and label actions. -/
theorem signed_group : ∀ g h : G, ∃ t : G,
    (∀ i, perm t i = perm g (perm h i)) ∧
    (∀ k, axes t k = axes h (axes g k) ∧ sign t k = sign g k * sign h (axes g k)) :=
  by decide +kernel

theorem faithful : ∀ g h : G,
    (∀ k, axes g k = axes h k ∧ sign g k = sign h k) → g = h := by decide +kernel

/-- The box input for any permutation of the exact centre. -/
theorem box_reference {d : Parameters} (hd : IsReference d) (U : Point ≃ₗᵢ[ℝ] Point)
    (σ : Equiv.Perm I) (i j : I) (h : i < j) :
    |10^11 * ⟪U (X d (σ i)), U (X d (σ j))⟫ - (gramInt (σ i) (σ j) : ℝ)| ≤ 1 := by
  rw [U.inner_map_map]
  exact (gram_close hd _ _ (σ.injective.ne h.ne)).le

/-- The remaining global implication is a hypothesis, used only at this join. -/
theorem low_energy_statement
    (classify : ∀ d, IsReference d → ∀ Y, IsConfiguration Y → E Y ≤ E (X d) →
      Thomson30.Congruent Y (X d)) :
    ∃ d : Parameters, IsReference d ∧ (∀ s, IsReference s → s = d) ∧
      Symmetric (X d) ∧ EnergyRange (X d) ∧
      ∀ Y, IsConfiguration Y → E Y ≤ E (X d) → Thomson30.Congruent Y (X d) := by
  obtain ⟨d,h,u,s,e⟩ := reference
  exact ⟨d,h,u,s,e,classify d h⟩

end Signed30.Orbit

-- The local theorem audit includes private lemmas.
