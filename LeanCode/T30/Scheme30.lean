module
public import T30.Fan17
public import T30.Gauge30
@[expose] public section
set_option autoImplicit false
open T30
namespace Fold30
noncomputable section
abbrev add := Gauge.add
abbrev q := Gauge.Q
def scheme (p : Face.Price) (t : Face.P16.Tr) : FP.Fold :=
 ⟨p,fun i => [11329197739, 11560304845, 11693513767, 11883678733, 12013181829, 12197718460].getD i 0,t,Gauge.raw,add,q⟩
def sample := scheme ⟨0,fun _ => 0,0,0,0,0,0,0,0,0,0⟩ (fun _ _ => 0)
end
end Fold30
