module
public import T30.QuadRows

@[expose] public section

namespace T30.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ax9_0 : valid normalH band9.x band9.axis = true := by decide +kernel
theorem ax9_1 : valid mixed band9.x band9.mixed = true := by decide +kernel
theorem ax9_2 : valid yellow band9.x band9.yellow = true := by decide +kernel
theorem ax9 : AxisOK band9 := axis_sound ax9_0 ax9_1 ax9_2
end T30.Quad
