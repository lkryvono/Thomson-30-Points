module
public import T30.F30.XS2E0
public import T30.F30.XS2Geo

@[expose] public section

namespace F30.XS2
open Net N30.XS2
theorem combs_ok : ∀ k < W.ne, W.combOk Z k = true := allB_app (fun k hk => absurd hk (Nat.not_lt_zero k)) e0
end F30.XS2
