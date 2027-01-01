module
public import T30.Certificates.R6.TreesT
import all T30.Certificates.R6.TreesT

@[expose] public section
namespace T30.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region1335 : Walk (forest.check) 1335 1527 := batch_ok (a:=1335) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1527 : Walk (forest.check) 1527 1719 := batch_ok (a:=1527) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1719 : Walk (forest.check) 1719 1911 := batch_ok (a:=1719) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1911 : Walk (forest.check) 1911 2103 := batch_ok (a:=1911) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2103 : Walk (forest.check) 2103 2295 := batch_ok (a:=2103) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2295 : Walk (forest.check) 2295 2487 := batch_ok (a:=2295) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2487 : Walk (forest.check) 2487 2679 := batch_ok (a:=2487) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2679 : Walk (forest.check) 2679 2871 := batch_ok (a:=2679) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2871 : Walk (forest.check) 2871 3063 := batch_ok (a:=2871) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region3063 : Walk (forest.check) 3063 3255 := batch_ok (a:=3063) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region3255 : Walk (forest.check) 3255 3375 := batch_ok (a:=3255) (n:=120) (f:=forest.check) (by decide +kernel)
theorem regionSub2 : Walk (forest.check) 1335 3375 :=
  region1335 |>.join region1527 |>.join region1719 |>.join region1911 |>.join region2103 |>.join region2295 |>.join region2487 |>.join region2679 |>.join region2871 |>.join region3063 |>.join region3255
end T30.Wide.T
