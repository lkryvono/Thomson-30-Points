module
public import T30.N30.X

@[expose] public section

namespace N30.X
open Net
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c0 : allB (fun k => Z.classOk (Nat.add 0 k)) 83 = true := by decide +kernel
end N30.X
