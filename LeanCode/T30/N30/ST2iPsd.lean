module
public import T30.N30.ST2i

@[expose] public section

namespace N30.ST2i
open Net
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem psd : CAP.BallPSD.check Z.P Z.K.D.rows Z.cols = true := by decide +kernel
end N30.ST2i
