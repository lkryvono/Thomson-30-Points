module
public import T30.F30.RCell

@[expose] public section

namespace F30.R
open Net N30.R
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem e0 : allB (fun k => W.combOk Z (Nat.add 0 k)) 49 = true := by decide +kernel
end F30.R
