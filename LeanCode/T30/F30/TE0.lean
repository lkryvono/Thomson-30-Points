module
public import T30.F30.TCell

@[expose] public section

namespace F30.T
open Net N30.T
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem e0 : allB (fun k => W.combOk Z (Nat.add 0 k)) 64 = true := by decide +kernel
theorem e64 : allB (fun k => W.combOk Z (Nat.add 64 k)) 55 = true := by decide +kernel
end F30.T
