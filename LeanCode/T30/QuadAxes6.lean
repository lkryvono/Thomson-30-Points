module
public import T30.QuadRows

@[expose] public section

namespace T30.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ax6_0 : valid normalH band6.x band6.axis = true := by decide +kernel
theorem ax6_1 : valid mixed band6.x band6.mixed = true := by decide +kernel
theorem ax6_2 : valid yellow band6.x band6.yellow = true := by decide +kernel
theorem ax6 : AxisOK band6 := axis_sound ax6_0 ax6_1 ax6_2
end T30.Quad
