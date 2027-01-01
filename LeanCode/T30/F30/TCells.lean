module
public import T30.F30.TE0
public import T30.F30.TGeo

@[expose] public section

namespace F30.T
open Net N30.T
theorem combs_ok : ∀ k < W.ne, W.combOk Z k = true := allB_app (allB_app (fun k hk => absurd hk (Nat.not_lt_zero k)) e0) e64
end F30.T
