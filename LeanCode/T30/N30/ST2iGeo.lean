module
public import T30.N30.ST2i

@[expose] public section

namespace N30.ST2i
open Net
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem size : Z.sizeOk = true := by decide +kernel
theorem chord : allB Z.chordOk Z.K.n = true := by decide +kernel
theorem lin : Z.K.linOk = true := by decide +kernel
theorem fin : Z.K.endOk = true := by decide +kernel
end N30.ST2i
