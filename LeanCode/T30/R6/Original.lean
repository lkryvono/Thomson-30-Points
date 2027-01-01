module
public import T30.R6.Actual
public import T30.LabelMap

@[expose] public section

/-! `original`: the conclusion for a renumbered minimizer gives the conclusion for the minimizer itself.
`Settled` says that the hulls in the end list of a plan belong only to the reference configuration. -/
namespace T30.Assembly
open CaseGeometry Thomson30
noncomputable section

theorem original {Y : Config} {d : Parameters} (hd : IsReference d) (hy : minimizes Y)
    (ρ : Equiv.Perm Label)
    (close : minimizes (Y ∘ ρ) → T30.Congruent (Y ∘ ρ) (X d)) :
    T30.Congruent Y (X d) := by
  have t : T30.Congruent (Y ∘ ρ) Y := ⟨LinearIsometryEquiv.refl ℝ _,ρ,fun _ => rfl⟩
  have m : minimizes (Y ∘ ρ) := ⟨admissible_congruent t hy.1,
    fun Z h => (energy_congruent t).trans_le (hy.2 Z h)⟩
  obtain ⟨R,σ,z⟩ := close m
  refine ⟨R,ρ.symm.trans σ,fun i => ?_⟩
  simpa only [Function.comp_apply,Equiv.apply_symm_apply,Equiv.trans_apply] using z (ρ.symm i)

def Settled (s : Plan) :=
  ∀ {d : Parameters}, IsReference d → ∀ {Y : Config} (A : Faceted Y), Actual A →
    ∀ {σ code}, code ∈ s.ends → Labels.Realizes A σ code → T30.Congruent Y (X d)
end
end T30.Assembly
