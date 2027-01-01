module
public import T30.QuadRows

@[expose] public section

namespace T30.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ax4_0 : valid normalH band4.x band4.axis = true := by decide +kernel
theorem ax4_1 : valid mixed band4.x band4.mixed = true := by decide +kernel
theorem ax4_2 : valid yellow band4.x band4.yellow = true := by decide +kernel
theorem ax4 : AxisOK band4 := axis_sound ax4_0 ax4_1 ax4_2
end T30.Quad
