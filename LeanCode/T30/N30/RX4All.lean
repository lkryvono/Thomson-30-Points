module
public import T30.Certificates.N30.RX4P0
public import T30.Certificates.N30.RX4P4
public import T30.Certificates.N30.RX4P8
public import T30.Certificates.N30.RX4P12
public import T30.Certificates.N30.RX4P16
public import T30.Certificates.N30.RX4P20
public import T30.Certificates.N30.RX4P24
public import T30.Certificates.N30.RX4P28
public import T30.Certificates.N30.RX4C0
public import T30.Certificates.N30.RX4C28
public import T30.Certificates.N30.RX4C58
public import T30.Certificates.N30.RX4C89
public import T30.Certificates.N30.RX4C120
public import T30.Certificates.N30.RX4C153
public import T30.Certificates.N30.RX4C185
public import T30.Certificates.N30.RX4C216
public import T30.N30.RX4Psd
public import T30.N30.RX4Geo
public import T30.Net.Join
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace N30.RX4
open Net
theorem mix : ∀ i < Z.K.n, Z.K.rowOk i = true := by
  intro i hi
  change i < 30 at hi
  interval_cases i
  · exact m0
  · exact m1
  · exact m2
  · exact m3
  · exact m4
  · exact m5
  · exact m6
  · exact m7
  · exact m8
  · exact m9
  · exact m10
  · exact m11
  · exact m12
  · exact m13
  · exact m14
  · exact m15
  · exact m16
  · exact m17
  · exact m18
  · exact m19
  · exact m20
  · exact m21
  · exact m22
  · exact m23
  · exact m24
  · exact m25
  · exact m26
  · exact m27
  · exact m28
  · exact m29
theorem one : ∀ i < Z.K.n, Z.K.oneOk i = true := by
  intro i hi
  change i < 30 at hi
  interval_cases i
  · exact o0
  · exact o1
  · exact o2
  · exact o3
  · exact o4
  · exact o5
  · exact o6
  · exact o7
  · exact o8
  · exact o9
  · exact o10
  · exact o11
  · exact o12
  · exact o13
  · exact o14
  · exact o15
  · exact o16
  · exact o17
  · exact o18
  · exact o19
  · exact o20
  · exact o21
  · exact o22
  · exact o23
  · exact o24
  · exact o25
  · exact o26
  · exact o27
  · exact o28
  · exact o29
theorem cls : ∀ k < Z.nc, Z.classOk k = true := allB_app (allB_app (allB_app (allB_app (allB_app (allB_app (allB_app (allB_app (fun k hk => absurd hk (Nat.not_lt_zero k)) c0) c28) c58) c89) c120) c153) c185) c216
end N30.RX4
