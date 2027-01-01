module
public import T30.R6.TreesN
import all T30.R6.TreesN

@[expose] public section
namespace T30.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region0 : Walk (forest.check) 0 27 := batch_ok (a:=0) (n:=27) (f:=forest.check) (by decide +kernel)
theorem region27 : Walk (forest.check) 27 43 := batch_ok (a:=27) (n:=16) (f:=forest.check) (by decide +kernel)
theorem region43 : Walk (forest.check) 43 176 := batch_ok (a:=43) (n:=133) (f:=forest.check) (by decide +kernel)
theorem region176 : Walk (forest.check) 176 252 := batch_ok (a:=176) (n:=76) (f:=forest.check) (by decide +kernel)
theorem region252 : Walk (forest.check) 252 264 := batch_ok (a:=252) (n:=12) (f:=forest.check) (by decide +kernel)
theorem region264 : Walk (forest.check) 264 279 := batch_ok (a:=264) (n:=15) (f:=forest.check) (by decide +kernel)
theorem region279 : Walk (forest.check) 279 386 := batch_ok (a:=279) (n:=107) (f:=forest.check) (by decide +kernel)
theorem region386 : Walk (forest.check) 386 494 := batch_ok (a:=386) (n:=108) (f:=forest.check) (by decide +kernel)
theorem region494 : Walk (forest.check) 494 595 := batch_ok (a:=494) (n:=101) (f:=forest.check) (by decide +kernel)
theorem region595 : Walk (forest.check) 595 749 := batch_ok (a:=595) (n:=154) (f:=forest.check) (by decide +kernel)
theorem region749 : Walk (forest.check) 749 941 := batch_ok (a:=749) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region941 : Walk (forest.check) 941 1133 := batch_ok (a:=941) (n:=192) (f:=forest.check) (by decide +kernel)
theorem regionSub0 : Walk (forest.check) 0 1133 :=
  region0 |>.join region27 |>.join region43 |>.join region176 |>.join region252 |>.join region264 |>.join region279 |>.join region386 |>.join region494 |>.join region595 |>.join region749 |>.join region941
end T30.Wide.N
