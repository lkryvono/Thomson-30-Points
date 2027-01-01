module
public import T30.R6.PlaneT

@[expose] public section
namespace T30.Wide.T
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate8 : B.gate 4 8 105526864324752 = true := by decide +kernel
end T30.Wide.T
