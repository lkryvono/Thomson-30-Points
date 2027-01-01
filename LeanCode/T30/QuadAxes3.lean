module
public import T30.QuadRows

@[expose] public section

namespace T30.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ax3_0 : valid normalH band3.x band3.axis = true := by decide +kernel
theorem ax3_1 : valid mixed band3.x band3.mixed = true := by decide +kernel
theorem ax3_2 : valid yellow band3.x band3.yellow = true := by decide +kernel
theorem ax3 : AxisOK band3 := axis_sound ax3_0 ax3_1 ax3_2
end T30.Quad
