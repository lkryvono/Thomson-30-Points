module
import all T30.Certificates.R6.TreesT
import all T30.Certificates.R6.BankT
public import T30.R6.PayT
public import T30.R6.CoverT
public import T30.R6.PassedT
public import T30.R6.VerifiedT

@[expose] public section
namespace T30.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem continuous : Faces B.plane :=
  Forest.finish (F:=forest) (D:=plan) ⟨ready,passed,cuboidAll⟩ regionAll
    (data.validL (L:=plan.L.len) (by change 1.0858 - Face.C ≤ (2400000000:ℝ) / Face.P16.S;norm_num [Face.C,Face.P16.S]) raw basic safe) baseline
end T30.Wide.T
