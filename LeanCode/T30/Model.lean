module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import T30.Showcase30

@[expose] public section

/-! Definitions of the statement of `Showcase.lean`: configurations of 30 unit vectors, the energy
and congruence. -/

open scoped BigOperators

namespace T30

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Label := Fin 30
abbrev Config := Fin 30 → V

noncomputable def energy (X : Fin 30 → V) : ℝ :=
  ∑ i : Fin 30, ∑ j : Fin 30, if i < j then (‖X i - X j‖)⁻¹ else (0 : ℝ)

def admissible (X : Fin 30 → V) : Prop := Function.Injective X ∧ ∀ i, ‖X i‖ = 1

def Congruent (Y X : Config) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 30)), ∀ i, Y i = R (X (σ i))

end T30

-- The local theorem audit includes private lemmas.
