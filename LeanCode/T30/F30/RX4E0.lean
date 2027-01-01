module
public import T30.F30.RX4Cell

@[expose] public section

namespace F30.RX4
open Net N30.RX4
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem e0 : allB (fun k => W.combOk Z (Nat.add 0 k)) 51 = true := by decide +kernel
end F30.RX4
