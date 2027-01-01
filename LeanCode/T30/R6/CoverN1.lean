module
public import T30.R6.TreesN
import all T30.R6.TreesN

@[expose] public section
namespace T30.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region1133 : Walk (forest.check) 1133 1325 := batch_ok (a:=1133) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1325 : Walk (forest.check) 1325 1517 := batch_ok (a:=1325) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1517 : Walk (forest.check) 1517 1709 := batch_ok (a:=1517) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1709 : Walk (forest.check) 1709 1901 := batch_ok (a:=1709) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1901 : Walk (forest.check) 1901 2093 := batch_ok (a:=1901) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2093 : Walk (forest.check) 2093 2285 := batch_ok (a:=2093) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2285 : Walk (forest.check) 2285 2477 := batch_ok (a:=2285) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2477 : Walk (forest.check) 2477 2669 := batch_ok (a:=2477) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2669 : Walk (forest.check) 2669 2861 := batch_ok (a:=2669) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2861 : Walk (forest.check) 2861 3053 := batch_ok (a:=2861) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region3053 : Walk (forest.check) 3053 3245 := batch_ok (a:=3053) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region3245 : Walk (forest.check) 3245 3375 := batch_ok (a:=3245) (n:=130) (f:=forest.check) (by decide +kernel)
theorem regionSub1 : Walk (forest.check) 1133 3375 :=
  region1133 |>.join region1325 |>.join region1517 |>.join region1709 |>.join region1901 |>.join region2093 |>.join region2285 |>.join region2477 |>.join region2669 |>.join region2861 |>.join region3053 |>.join region3245
end T30.Wide.N
