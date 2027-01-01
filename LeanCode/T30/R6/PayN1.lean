module
public import T30.R6.TreesN
import all T30.R6.TreesN

@[expose] public section
namespace T30.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboid1152 : Walk (forest.pay plan) 1152 1248 := batch_ok (a:=1152) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid1248 : Walk (forest.pay plan) 1248 1344 := batch_ok (a:=1248) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid1344 : Walk (forest.pay plan) 1344 1364 := batch_ok (a:=1344) (n:=20) (f:=forest.pay plan) (by decide +kernel)
theorem cuboidSub1 : Walk (forest.pay plan) 1152 1364 :=
  cuboid1152 |>.join cuboid1248 |>.join cuboid1344
end T30.Wide.N
