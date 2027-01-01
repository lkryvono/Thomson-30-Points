module
meta import T30Reader
public import T30.ExtractBad
public import T30.Output

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace T30.Search.Packed
noncomputable section
variable (t : Tables30) (s : State30) (w b x l c : Nat) (p : Move30)
theorem eightRaw (ok : (branch30 t s (args w b x l c) p).bad = 0) :
    Nat.xor (pinD t s (args w b x l c) p).q5 (ones30 w*t.d8) = 0 := by
  rw [smoothEq] at ok
  extract30 ok "LLLLLLLLLLR"
end
end T30.Search.Packed
