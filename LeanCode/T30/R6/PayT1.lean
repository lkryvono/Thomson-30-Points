module
public import T30.Certificates.R6.TreesT
import all T30.Certificates.R6.TreesT

@[expose] public section
namespace T30.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboid1152 : Walk (forest.pay plan) 1152 1248 := batch_ok (a:=1152) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid1248 : Walk (forest.pay plan) 1248 1344 := batch_ok (a:=1248) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid1344 : Walk (forest.pay plan) 1344 1440 := batch_ok (a:=1344) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid1440 : Walk (forest.pay plan) 1440 1536 := batch_ok (a:=1440) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid1536 : Walk (forest.pay plan) 1536 1632 := batch_ok (a:=1536) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid1632 : Walk (forest.pay plan) 1632 1728 := batch_ok (a:=1632) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid1728 : Walk (forest.pay plan) 1728 1824 := batch_ok (a:=1728) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid1824 : Walk (forest.pay plan) 1824 1920 := batch_ok (a:=1824) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid1920 : Walk (forest.pay plan) 1920 2016 := batch_ok (a:=1920) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid2016 : Walk (forest.pay plan) 2016 2112 := batch_ok (a:=2016) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid2112 : Walk (forest.pay plan) 2112 2131 := batch_ok (a:=2112) (n:=19) (f:=forest.pay plan) (by decide +kernel)
theorem cuboidSub1 : Walk (forest.pay plan) 1152 2131 :=
  cuboid1152 |>.join cuboid1248 |>.join cuboid1344 |>.join cuboid1440 |>.join cuboid1536 |>.join cuboid1632 |>.join cuboid1728 |>.join cuboid1824 |>.join cuboid1920 |>.join cuboid2016 |>.join cuboid2112
end T30.Wide.T
