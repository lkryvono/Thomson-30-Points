module
meta import T30Reader
public import T30.Twin.RawGuards

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 24000
namespace T30.Twin.Search.Packed
noncomputable section

variable (t : Tables30) (s : State30) (w b x l c : Nat) (p : Move30) (A M : Nat)
theorem swapChecks (d e : Edit) (t : Tables30) (l : Nat) (u v : State30) (a : d=e) (b : u=v)
    (check : CheckedM (Sim.mk e 4294967295) t l v) : Checked d t l u := by
  rw [a,b]
  exact specialized _ _ _ _ check

theorem formEq : form t s (args w b x l c) p =
    ⟨s,w,tw_endPlain t s (args w b x l c) p,b,Words.chosen w x,Words.hole w c⟩ := by
  unfold form
  rewrite [tw_endRestore]
  kernel_rfl

theorem compiledLink : tw_branch30 t s (args w b x l c) p =
    tw_varPost t s (args w b x l c) p (tw_endPlain t s (args w b x l c) p) (nat_lit 4294967295) :=
  (tw_smoothEq t s (args w b x l c) p).trans (postLink _ _ _ _)
theorem allGuards : Checked (form t s (args w b x l c) p) t l (tw_branch30 t s (args w b x l c) p) :=
  swapChecks _ _ _ _ _ _ (formEq t s w b x l c p) (compiledLink t s w b x l c p)
    (varChecked t s w b x l c p (tw_endPlain t s (args w b x l c) p) (nat_lit 4294967295))

theorem checked (t : Tables30) (s : Run30) :
    Checked (edit t s) t (hintsOf s.tape).left (output t s) :=
  hrec (fun z => Checked (form t (beforeBranch s) z ⟨(startsOf s).active,0⟩) t z.left
    (tw_branch30 t (beforeBranch s) z ⟨(startsOf s).active,0⟩))
    (fun _ _ _ _ _ => allGuards _ _ _ _ _ _ _ _) (hintsOf s.tape) rfl

end
end T30.Twin.Search.Packed
