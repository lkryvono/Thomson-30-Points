module
public import T30.R6.CoverN0
public import T30.R6.CoverN1

@[expose] public section
namespace T30.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem regionAll : Walk (forest.check) 0 3375 :=
  regionSub0 |>.join regionSub1
end T30.Wide.N
