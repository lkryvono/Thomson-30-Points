module
public import T30.F30.RE0
public import T30.F30.RGeo

@[expose] public section

namespace F30.R
open Net N30.R
theorem combs_ok : ∀ k < W.ne, W.combOk Z k = true := allB_app (fun k hk => absurd hk (Nat.not_lt_zero k)) e0
end F30.R
