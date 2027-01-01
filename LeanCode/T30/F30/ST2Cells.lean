module
public import T30.F30.ST2E0
public import T30.F30.ST2Geo

@[expose] public section

namespace F30.ST2
open Net N30.ST2
theorem combs_ok : ∀ k < W.ne, W.combOk Z k = true := allB_app (fun k hk => absurd hk (Nat.not_lt_zero k)) e0
end F30.ST2
