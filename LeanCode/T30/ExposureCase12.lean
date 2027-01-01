module
public import T30.ExposureData

@[expose] public section

namespace T30.Two
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem four_side112 : side1Ok four30 ec12 = true := by decide +kernel
theorem four_side212 : side2Ok four30 ec12 = true := by decide +kernel
theorem four_cross12 : crossOk four30 ec12 = true := by decide +kernel

end T30.Two
