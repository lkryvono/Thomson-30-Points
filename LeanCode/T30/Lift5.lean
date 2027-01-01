module
public import T30.Pool5
public import T30.WaveJoin
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace T30.One.Lane.Fix
open Cert Pool5
noncomputable section
/-- Rewrite any smooth table proof using only the two knot fields and the mesh and span functions. -/
theorem wave_on {d e : Data} {t s : Tables} {a : Nat → Nat}
    (k : d.k = e.k) (kn : d.kn = e.kn) (m : t.mesh = s.mesh) (u : t.span = s.span)
    (h : Wave.batch d t a 0 (d.k-1) = true) : Wave.batch e s a 0 (e.k-1) = true := by
  simp only [Wave.batch,Wave.strip,Wave.endR,Wave.col,geometry,k,kn,m,u] at h ⊢
  exact h
end
end T30.One.Lane.Fix
