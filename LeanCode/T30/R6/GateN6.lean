module
public import T30.R6.PlaneN

@[expose] public section
namespace T30.Wide.N
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate6 : B.gate 2 6 114341455537790 = true := by decide +kernel
end T30.Wide.N
