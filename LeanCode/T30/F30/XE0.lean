module
public import T30.F30.XCell

@[expose] public section

namespace F30.X
open Net N30.X
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem e0 : allB (fun k => W.combOk Z (Nat.add 0 k)) 48 = true := by decide +kernel
end F30.X
