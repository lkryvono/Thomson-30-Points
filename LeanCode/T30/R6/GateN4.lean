module
public import T30.R6.PlaneN

@[expose] public section
namespace T30.Wide.N
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate4 : B.gate 0 4 123167075845096 = true := by decide +kernel
end T30.Wide.N
