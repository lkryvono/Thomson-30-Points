module
public import T30.QuadRows

@[expose] public section

namespace T30.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ax0_0 : valid normalH band0.x band0.axis = true := by decide +kernel
theorem ax0_1 : valid mixed band0.x band0.mixed = true := by decide +kernel
theorem ax0_2 : valid yellow band0.x band0.yellow = true := by decide +kernel
theorem ax0 : AxisOK band0 := axis_sound ax0_0 ax0_1 ax0_2
end T30.Quad
