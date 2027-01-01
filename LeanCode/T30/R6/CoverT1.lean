module
public import T30.Certificates.R6.TreesT
import all T30.Certificates.R6.TreesT

@[expose] public section
namespace T30.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region493 : Walk (forest.check) 493 494 := batch_ok (a:=493) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region494 : Walk (forest.check) 494 504 := batch_ok (a:=494) (n:=10) (f:=forest.check) (by decide +kernel)
theorem region504 : Walk (forest.check) 504 508 := batch_ok (a:=504) (n:=4) (f:=forest.check) (by decide +kernel)
theorem region508 : Walk (forest.check) 508 509 := batch_ok (a:=508) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region509 : Walk (forest.check) 509 510 := batch_ok (a:=509) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region510 : Walk (forest.check) 510 610 := batch_ok (a:=510) (n:=100) (f:=forest.check) (by decide +kernel)
theorem region610 : Walk (forest.check) 610 724 := batch_ok (a:=610) (n:=114) (f:=forest.check) (by decide +kernel)
theorem region724 : Walk (forest.check) 724 732 := batch_ok (a:=724) (n:=8) (f:=forest.check) (by decide +kernel)
theorem region732 : Walk (forest.check) 732 759 := batch_ok (a:=732) (n:=27) (f:=forest.check) (by decide +kernel)
theorem region759 : Walk (forest.check) 759 951 := batch_ok (a:=759) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region951 : Walk (forest.check) 951 1143 := batch_ok (a:=951) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1143 : Walk (forest.check) 1143 1335 := batch_ok (a:=1143) (n:=192) (f:=forest.check) (by decide +kernel)
theorem regionSub1 : Walk (forest.check) 493 1335 :=
  region493 |>.join region494 |>.join region504 |>.join region508 |>.join region509 |>.join region510 |>.join region610 |>.join region724 |>.join region732 |>.join region759 |>.join region951 |>.join region1143
end T30.Wide.T
