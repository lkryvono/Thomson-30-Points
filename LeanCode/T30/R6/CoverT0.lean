module
public import T30.Certificates.R6.TreesT
import all T30.Certificates.R6.TreesT

@[expose] public section
namespace T30.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region0 : Walk (forest.check) 0 56 := batch_ok (a:=0) (n:=56) (f:=forest.check) (by decide +kernel)
theorem region56 : Walk (forest.check) 56 248 := batch_ok (a:=56) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region248 : Walk (forest.check) 248 252 := batch_ok (a:=248) (n:=4) (f:=forest.check) (by decide +kernel)
theorem region252 : Walk (forest.check) 252 253 := batch_ok (a:=252) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region253 : Walk (forest.check) 253 265 := batch_ok (a:=253) (n:=12) (f:=forest.check) (by decide +kernel)
theorem region265 : Walk (forest.check) 265 268 := batch_ok (a:=265) (n:=3) (f:=forest.check) (by decide +kernel)
theorem region268 : Walk (forest.check) 268 269 := batch_ok (a:=268) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region269 : Walk (forest.check) 269 283 := batch_ok (a:=269) (n:=14) (f:=forest.check) (by decide +kernel)
theorem region283 : Walk (forest.check) 283 295 := batch_ok (a:=283) (n:=12) (f:=forest.check) (by decide +kernel)
theorem region295 : Walk (forest.check) 295 386 := batch_ok (a:=295) (n:=91) (f:=forest.check) (by decide +kernel)
theorem region386 : Walk (forest.check) 386 490 := batch_ok (a:=386) (n:=104) (f:=forest.check) (by decide +kernel)
theorem region490 : Walk (forest.check) 490 493 := batch_ok (a:=490) (n:=3) (f:=forest.check) (by decide +kernel)
theorem regionSub0 : Walk (forest.check) 0 493 :=
  region0 |>.join region56 |>.join region248 |>.join region252 |>.join region253 |>.join region265 |>.join region268 |>.join region269 |>.join region283 |>.join region295 |>.join region386 |>.join region490
end T30.Wide.T
