module
public import T30.QuadRows

@[expose] public section

namespace T30.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ax10_0 : valid normalH band10.x band10.axis = true := by decide +kernel
theorem ax10_1 : valid mixed band10.x band10.mixed = true := by decide +kernel
theorem ax10_2 : valid yellow band10.x band10.yellow = true := by decide +kernel
theorem ax10 : AxisOK band10 := axis_sound ax10_0 ax10_1 ax10_2
end T30.Quad
