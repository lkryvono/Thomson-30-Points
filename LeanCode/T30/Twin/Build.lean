module
meta import T30Reader
public import T30.Twin.Sim

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
namespace T30.Twin.Search.Packed
noncomputable section

def pointSim (s : State30) (w b x c a m : Nat) : Sim :=
  ⟨⟨s,w,a,b,Words.chosen w x,Words.hole w c⟩,m⟩
variable (t : Tables30) (s : State30) (w b x l c : Nat) (p : Move30) (A M : Nat)

theorem varOpts : tw_varcand t s (args w b x l c) p A M =
    (pointSim s w b x c A M).options t := by
  gate_match
end
end T30.Twin.Search.Packed
