module
public import T30.F30.SCell

@[expose] public section

namespace F30.S
open Net N30.S
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem e0 : allB (fun k => W.combOk Z (Nat.add 0 k)) 64 = true := by decide +kernel
theorem e64 : allB (fun k => W.combOk Z (Nat.add 64 k)) 64 = true := by decide +kernel
theorem e128 : allB (fun k => W.combOk Z (Nat.add 128 k)) 15 = true := by decide +kernel
end F30.S
