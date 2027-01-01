module
public import T30.N30.X

@[expose] public section

namespace N30.X
open Net
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c83 : allB (fun k => Z.classOk (Nat.add 83 k)) 37 = true := by decide +kernel
end N30.X
