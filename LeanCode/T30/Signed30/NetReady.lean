module
public import T30.Signed30.OrbitJoin

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Signed30.Orbit
open Thomson30 Net T30.Ball T30.Ball.Cert
open scoped RealInnerProductSpace
def eU : ℤ := 6633521957982822203392

theorem net_ready {d : Parameters} (hd : IsReference d) :
    ∃ U : V ≃ₗᵢ[ℝ] V, let Z : Config 30 := U ∘ X d;
      (∀ i : I, Close (xPt netXs i.val) (Z i)) ∧ admissible Z ∧ stationary Z ∧
      energy Z = E (X d) ∧ 2^64 * energy Z ≤ (eU : ℝ) ∧
      ∀ i j : I, i ≠ j → |10^11 * ⟪Z i,Z j⟫ - (gramInt i j : ℝ)| ≤ 1 := by
  obtain ⟨U,h,a,s,e,g⟩ := net_reference hd
  refine ⟨U,h,a,s,e,?_,g⟩
  rw [e]
  apply le_trans (mul_le_mul_of_nonneg_left (energy_bounds hd).2 (by norm_num))
  norm_num [eU]
end Signed30.Orbit
