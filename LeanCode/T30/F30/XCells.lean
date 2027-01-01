module
public import T30.F30.XE0
public import T30.F30.XGeo

@[expose] public section

namespace F30.X
open Net N30.X
theorem combs_ok : ∀ k < W.ne, W.combOk Z k = true := allB_app (fun k hk => absurd hk (Nat.not_lt_zero k)) e0
end F30.X
