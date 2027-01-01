module
public import T30.ExposureData

@[expose] public section

namespace T30.Two
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem four_side111 : side1Ok four30 ec11 = true := by decide +kernel
theorem four_side211 : side2Ok four30 ec11 = true := by decide +kernel
theorem four_cross11 : crossOk four30 ec11 = true := by decide +kernel

end T30.Two
