module
public import T30.QuadRows

@[expose] public section

namespace T30.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ax5_0 : valid normalH band5.x band5.axis = true := by decide +kernel
theorem ax5_1 : valid mixed band5.x band5.mixed = true := by decide +kernel
theorem ax5_2 : valid yellow band5.x band5.yellow = true := by decide +kernel
theorem ax5 : AxisOK band5 := axis_sound ax5_0 ax5_1 ax5_2
end T30.Quad
