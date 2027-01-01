module
public import T30.R6.CoverT0
public import T30.R6.CoverT1
public import T30.R6.CoverT2

@[expose] public section
namespace T30.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem regionAll : Walk (forest.check) 0 3375 :=
  regionSub0 |>.join regionSub1 |>.join regionSub2
end T30.Wide.T
