module
public import T30.R6.PlaneT

@[expose] public section
namespace T30.Wide.T
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate5 : B.gate 1 5 118752339217160 = true := by decide +kernel
end T30.Wide.T
