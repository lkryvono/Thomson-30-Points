module
public import T30.Certificates.Scan30.Done0
public import T30.Certificates.Scan30.Done1
public import T30.Certificates.Scan30.Done2
public import T30.Certificates.Scan30.Done3
public import T30.Certificates.Scan30.Done4
public import T30.Certificates.Scan30.Done5
public import T30.Certificates.Scan30.Done6
public import T30.Certificates.Scan30.Done7
public import T30.Certificates.Scan30.Done8
public import T30.Certificates.Scan30.Done9
public import T30.Certificates.Scan30.Done10
public import T30.Certificates.Scan30.Done11

/-! Every class of the census is searched: the hull of a minimizer is one of the triangulations of `lists`. -/

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
open T30.Assembly T30.CaseGeometry
namespace T30.Closing
theorem hulls (v : Valid) {Y : Config} (A : Faceted Y) (h : Actual A) :
    ∃ l ∈ lists, ∃ (c : ℕ) (σ : Labels.Numbering), c ∈ l ∧ Labels.Realizes A σ c :=
  live (app (app (app (done0 v) (app (done1 v) (done2 v))) (app (done3 v) (app (done4 v) (done5 v)))) (app (app (done6 v) (app (done7 v) (done8 v))) (app (done9 v) (app (done10 v) (done11 v))))) (by decide +kernel) A h
end T30.Closing
end
