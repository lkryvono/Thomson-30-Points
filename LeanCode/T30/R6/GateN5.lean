module
public import T30.R6.PlaneN

@[expose] public section
namespace T30.Wide.N
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate5 : B.gate 1 5 118754265691443 = true := by decide +kernel
end T30.Wide.N
