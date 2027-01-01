module
public import T30.Maps30.Join
public import T30.Maps30.Keys
public import T30.Label30B
public import T30.Wrap8
public import T30.NetJoin

/-!
# The theorem for 30 points from the counts, the searches and the boxes

`thomson30_of` has four hypotheses:

* `counts`: the numbers of vertices of each degree of a minimizer are those of one of the classes of the search;
* `live`: the hull of a minimizer in such a class is one of the triangulations of the lists of the search;
* `whole`: the boxes are those of the triangulations of `T30.BoxInventory`;
* `paid`: no box contains another minimizer, when the spherical cap has its net.

The label table (`X3.labelB`), its certificates for the triangulations (`fates`) and the net (`hasNet`) are filled
in here.
-/

@[expose] public section
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Maps30
open T30 T30.CaseGeometry T30.Labels T30.Assembly T30.Assembly.Production T30.NetPaid

/-- The boxes use the net of the spherical cap and no other hypothesis. -/
theorem net : NetOK := fun h => Ball.Cert.Packed.hasNet h

/-- The plan of the last step: the end points are the triangulations with boxes. -/
def last : Plan := attach (endPlan8 ⟨∅,∅,∅,∅,∅⟩)

theorem thomson30_of (counts : Counts)
    (live : ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A ∈ Census.live →
      ∃ l ∈ classes, ∃ (code : ℕ) (σ : Numbering), code ∈ l ∧ Realizes A σ code)
    (whole : roster8.map Prod.fst = singleCodes ++ branchCodes)
    (paid : NetOK → Payments8) : Thomson30.Statement :=
  finish8 last (fun _ h => h) counts
    (fun A a h => by
      obtain ⟨l,hl,code,σ,m,r⟩ := live A a h
      exact ⟨code,σ,inside (keys whole) hl code m,r⟩)
    (route _) (labels _ X3.labelB) (paid net)
end Maps30
end
end
