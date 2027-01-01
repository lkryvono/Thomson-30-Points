module
public import T30.QuadRows

@[expose] public section

namespace T30.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ax1_0 : valid normalH band1.x band1.axis = true := by decide +kernel
theorem ax1_1 : valid mixed band1.x band1.mixed = true := by decide +kernel
theorem ax1_2 : valid yellow band1.x band1.yellow = true := by decide +kernel
theorem ax1 : AxisOK band1 := axis_sound ax1_0 ax1_1 ax1_2
end T30.Quad
