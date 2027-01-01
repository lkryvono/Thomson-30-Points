module
public import T30.F30.ST2iE0
public import T30.F30.ST2iGeo

@[expose] public section

namespace F30.ST2i
open Net N30.ST2i
theorem combs_ok : ∀ k < W.ne, W.combOk Z k = true := allB_app (allB_app (allB_app (fun k hk => absurd hk (Nat.not_lt_zero k)) e0) e64) e128
end F30.ST2i
