module
public import T30.F30.ST2iCell

@[expose] public section

namespace F30.ST2i
open Net N30.ST2i
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem shape : Z.shapeOk = true := by decide +kernel
theorem wsize : W.sizeOk = true := by decide +kernel
theorem planes_ok : allB (W.planeOk Z N30.xc 9) W.m = true := by decide +kernel
theorem dirs : allB W.dirOk W.nd = true := by decide +kernel
theorem shells_ok : allB (W.shellOk Z) W.ns = true := by decide +kernel
theorem chain : W.chainOk Z = true := by decide +kernel
theorem cube : allB Z.cubeOk Z.nc = true := by decide +kernel
theorem bend : allB ((Z.rows W).bend W.m) Z.K.n = true := by decide +kernel
theorem gap : W.gapOk Z = true := by decide +kernel
end F30.ST2i
