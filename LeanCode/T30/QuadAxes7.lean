module
public import T30.QuadRows

@[expose] public section

namespace T30.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ax7_0 : valid normalH band7.x band7.axis = true := by decide +kernel
theorem ax7_1 : valid mixed band7.x band7.mixed = true := by decide +kernel
theorem ax7_2 : valid yellow band7.x band7.yellow = true := by decide +kernel
theorem ax7 : AxisOK band7 := axis_sound ax7_0 ax7_1 ax7_2
end T30.Quad
