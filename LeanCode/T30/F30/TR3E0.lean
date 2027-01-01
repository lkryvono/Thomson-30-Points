module
public import T30.F30.TR3Cell

@[expose] public section

namespace F30.TR3
open Net N30.TR3
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem e0 : allB (fun k => W.combOk Z (Nat.add 0 k)) 64 = true := by decide +kernel
theorem e64 : allB (fun k => W.combOk Z (Nat.add 64 k)) 31 = true := by decide +kernel
end F30.TR3
