module
public import T30.ExposureData

@[expose] public section

namespace T30.Two
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem four_base : baseOk four30 = true := by decide +kernel
theorem four_free : freeOk four30 = true := by decide +kernel
theorem four_pair : pairOk four30 = true := by decide +kernel
theorem four_total : totalOk four30 = true := by decide +kernel

end T30.Two
