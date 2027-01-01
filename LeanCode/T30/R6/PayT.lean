module
public import T30.R6.PayT0
public import T30.R6.PayT1

@[expose] public section
namespace T30.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboidAll : Walk (forest.pay plan) 0 2131 :=
  cuboidSub0 |>.join cuboidSub1
end T30.Wide.T
