module
public import T30.F30.TR3E0
public import T30.F30.TR3Geo

@[expose] public section

namespace F30.TR3
open Net N30.TR3
theorem combs_ok : ∀ k < W.ne, W.combOk Z k = true := allB_app (allB_app (fun k hk => absurd hk (Nat.not_lt_zero k)) e0) e64
end F30.TR3
