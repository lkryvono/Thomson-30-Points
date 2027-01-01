module
public import T30.Join30.Lists
public import T30.Scan30.Closing
public import T30.Count15
public import T30.FacesPaid
public import T30.FoldBridge
public import T30.Maps30.End

/-!
# The theorem for 30 points from the searches and the boxes

`close`: the faces are paid (`X3.facesPaid`), every class of degrees is searched, and the lists of the search are
lists with certificates. What is left are the searches themselves (`found`) and the boxes (`whole`, `paid`).
-/

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace T30.Join30
open T30.CaseGeometry T30.Labels T30.Assembly T30.Assembly.Production T30.NetPaid

/-- Every possible class of degrees is searched. -/
theorem counts : Counts := fun A a => (Census.complete a.ready a.max a.eight).1

/-- The faces of the hull of a minimizer are paid. -/
theorem valid : Closing.Valid := X3.fold X3.facesPaid

theorem close
    (found : Closing.Valid → ∀ {Y : Config} (A : Faceted Y), Actual A →
      ∃ l ∈ Closing.lists, ∃ (c : ℕ) (σ : Numbering), c ∈ l ∧ Realizes A σ c)
    (whole : roster8.map Prod.fst = singleCodes ++ branchCodes)
    (paid : NetOK → Payments8) : Thomson30.Statement :=
  Maps30.thomson30_of counts
    (fun A a _ => by
      obtain ⟨l,hl,c,σ,m,r⟩ := found valid A a
      obtain ⟨k,hk,n⟩ := within l hl c m
      exact ⟨k,hk,c,σ,n,r⟩)
    whole paid
end T30.Join30
end
end
