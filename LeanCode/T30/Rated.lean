module
public import T30.JetAudit
public import T30.NodeCurve9

/-! What the bounds of the second derivatives have to give, independent of the test that proves them. -/
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T30.One.Lane.Fix
open Cert T30.Face
noncomputable section
/-- Bounds for one direction of an edge on the interval number `k`; `w` holds them in its lanes. -/
structure Caps6 (d : Data) (dr k w : ℕ) (s : ℝ) : Prop where
  mr : mrR (model d dr k).w s ≤ lc w 0
  C : (model d dr k).C.dd s ≤ lc w 1
  A : (model d dr k).a.dd s ≤ lc w 2
  B : (model d dr k).b.dd s ≤ lc w 3
  Z : (model d dr k).z.dd s ≤ lc w 4
  R : (direct d (dr/2)).dd s ≤ lc w 5
structure Opp6 (p q : ℕ) : Prop where
  a : atN p 128 0 = atN q 128 0
  b : lane p 5 = lane q 5
  c : lane p 2 = lane q 3
  d : lane p 3 = lane q 2
theorem Caps.six {d : Data} {dr k w : ℕ} {s : ℝ} (h : Caps d dr k w s) : Caps6 d dr k w s :=
  ⟨h.mr,h.C,h.A,h.B,h.Z,h.R⟩
theorem OppLanes.six {p q : ℕ} (h : OppLanes p q) : Opp6 p q := ⟨h.a,h.b,h.c,h.d⟩
theorem Caps6.turn {d : Data} {e k p q : ℕ} {s : ℝ} (v : Caps6 d (2*e) k p s)
    (w : -(model d (2*e) k).z.dd s ≤ lc q 4) (u : Opp6 p q) : Caps6 d (2*e+1) k q s := by
  have t := flip_model d k e s
  constructor
  · rw [t.w,lc,← two_lanes u.a (by decide)];exact v.mr
  · rw [t.C,lc,← two_lanes u.a (by decide)];exact v.C
  · rw [t.Add,lc,← u.d];exact v.B
  · rw [t.Bdd,lc,← u.c];exact v.A
  · rwa [t.Zdd]
  · rw [show (2*e+1)/2=2*e/2 by omega,lc,← u.b];exact v.R
end
end T30.One.Lane.Fix
namespace T30.Node
open T30.One Lane Lane.Fix Cert
/-- The table `rows` bounds the second derivatives of all edges on all intervals. -/
structure Rated (d : Data) (rows : ℕ → ℕ) : Prop where
  caps : ∀ dr k, dr < 168 → ∀ (X : Segment) (r : ℝ), Slab d k X → X.inside r →
    Caps6 d dr k (atN (rows dr) 768 k) r
  opp : ∀ n k, n < 84 → k < d.k-1 → Opp6 (atN (rows (2*n)) 768 k) (atN (rows (2*n+1)) 768 k)
theorem rated_of {d : Data} {t : Tables} {a rows : ℕ → ℕ} (sn : Sensor d t a) (kn : knots d = true)
    (top : topology d = true) (aud : every (B4.audit d t rows) 84 = true) : Rated d rows := by
  constructor
  · intro dr k b X r u x
    have e : dr/2 < 84 := by omega
    have p := sn.tab_both (spanK kn u.index) (s:=r) ⟨u.low.trans x.1,x.2.trans u.high⟩ top e
      (forall_ok aud _ e)
    rcases show dr=2*(dr/2) ∨ dr=2*(dr/2)+1 by omega with h|h
    · rw [h];exact p.1.six
    rw [h];exact p.2.1.six
  intro n k b h
  have q := forall_ok (unbind (unbind (unbind (unbind (forall_ok aud n b))))) k h
  exact (smooth_entry (dr:=2*n) q).opp.six
end T30.Node
