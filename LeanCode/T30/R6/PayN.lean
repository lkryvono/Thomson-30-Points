module
public import T30.R6.PayN0
public import T30.R6.PayN1

@[expose] public section
namespace T30.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboidAll : Walk (forest.pay plan) 0 1364 :=
  cuboidSub0 |>.join cuboidSub1
end T30.Wide.N
