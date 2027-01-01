module
meta import T30Reader
public import T30.Twin.Width
public import T30.Twin.After

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T30.Twin.Search.Packed

variable {d : Edit} {t : Tables30}

structure FitsInput (d : Edit) : Prop where
  rowsOK : ∀ j, FitsWord d.w (rows d.s j)
  L : ∀ g, FitsWord d.w (d.L g)
  c : FitsWord d.w d.c

structure FitsSweep (w : Nat) (u : Sweep) : Prop where
  rem : FitsWord w u.rem
  lab : ∀ g, FitsWord w (u.lab g)

theorem FitsInput.put (p : FitsInput d) (j : Nat) : FitsWord d.w (d.put j) :=
  fitOr (fitOr (fitOr (p.rowsOK j) (fitAnd (fitSpray _ _ _) _))
    (fitAnd (fitSpray _ _ _) _)) (fitAnd (fitSpray _ _ _) _)

theorem FitsInput.init (p : FitsInput d) (t : Tables30) : FitsSweep d.w (d.init t) := by
  have known : FitsWord d.w (d.unknown t) :=
    fitOr (fitCut (fitUsed (d:=d) p.rowsOK) _) (fitRight _ p.c)
  have shut : FitsWord d.w (d.closed t) := fitCut known _
  exact ⟨fitCut known _,fun g => fitOr (p.L g) (fitCut (fitAnd shut _) _)⟩

theorem FitsSweep.advance {u : Sweep} (h : FitsSweep d.w u) (t : Tables30) (g : Nat) :
    FitsSweep d.w (d.advance t u g) := by
  have n : FitsWord d.w (d.need t u g) :=
    fitCut (fitAnd (fitAnd h.rem _) _) _
  refine ⟨fitCut h.rem _,fun j => ?_⟩
  change FitsWord d.w (if j=g then u.lab g ||| d.need t u g else u.lab j)
  split
  · exact fitOr (h.lab _) n
  · exact h.lab _

theorem FitsInput.finish (p : FitsInput d) (t : Tables30) : FitsSweep d.w (d.finish t) :=
  FitsSweep.advance (FitsSweep.advance (FitsSweep.advance (FitsSweep.advance (FitsSweep.advance (p.init t) _ _) _ _) _ _) _ _) _ _

end T30.Twin.Search.Packed
