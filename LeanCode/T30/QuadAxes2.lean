module
public import T30.QuadRows

@[expose] public section

namespace T30.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ax2_0 : valid normalH band2.x band2.axis = true := by decide +kernel
theorem ax2_1 : valid mixed band2.x band2.mixed = true := by decide +kernel
theorem ax2_2 : valid yellow band2.x band2.yellow = true := by decide +kernel
theorem ax2 : AxisOK band2 := axis_sound ax2_0 ax2_1 ax2_2
end T30.Quad
