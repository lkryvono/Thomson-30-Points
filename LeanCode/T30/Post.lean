module
meta import T30Reader
public import T30.Link
public import T30.Stage
public import T30.Cover

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace T30.Search.Packed
noncomputable section

structure Extras where
  l4 : Nat
  l5 : Nat
  l6 : Nat
  l7 : Nat
  cap : Nat
  live : Nat
  paid : Nat
  dying : Nat
  lane : Nat

def extra (s : State30) : Extras :=
  ⟨s.l4,s.l5,s.l6,s.l7,s.cap6,s.active,s.paid,s.dying,s.lane⟩
def mixed (w m : Nat) (u : Sweep) (cap live c : Nat) : Extras :=
  ⟨u.lab 4,u.lab 5,u.lab 6,u.lab 7,cap,live,spM w m c 4,spM w m c 5,(c >>> 6) &&& (ones30 w*3)⟩
def extras (d : Edit) (t : Tables30) (c : Nat) :=
  mixed d.w (nat_lit 4294967295) (d.finish t) (d.ceiling t) (d.cont t c) c
variable (t : Tables30) (s : State30) (w b x l c : Nat) (p : Move30) (A M : Nat)

def simExtras (d : Sim) (t : Tables30) (c : Nat) :=
  mixed d.w d.m (d.finish t) (d.ceiling t) (d.cont t c) c
theorem viaSim (d : Edit) (t : Tables30) (c : Nat) :
    simExtras (Sim.mk d (nat_lit 4294967295)) t c = extras d t c := by
  unfold simExtras extras
  rewrite [sameSweep,sameCeil,sameCont]
  kernel_rfl

theorem varInfo : extra (varPost t s (args w b x l c) p A M) =
    simExtras (pointSim s w b x c A M) t c := by
  kernel_rfl

theorem postSmooth : extra (smooth30 t s (args w b x l c) p) =
    extras ⟨s,w,endPlain t s (args w b x l c) p,b,Words.chosen w x,Words.hole w c⟩ t c := by
  let d : Edit := ⟨s,w,endPlain t s (args w b x l c) p,b,Words.chosen w x,Words.hole w c⟩
  exact (congrArg extra (postLink t s (args w b x l c) p)).trans
    ((varInfo t s w b x l c p d.a (nat_lit 4294967295)).trans (viaSim d t c))
theorem postRaw : extra (branch30 t s (args w b x l c) p) =
    extras (form t s (args w b x l c) p) t c := by
  unfold form
  rewrite [smoothEq,endRestore]
  exact postSmooth _ _ _ _ _ _ _ _

theorem postSig (h : Hints30) (one : h.one=ones30 h.width) :
    extra (branch30 t s h p) = extras (form t s h p) t h.code :=
  hrec (fun z => extra (branch30 t s z p) = extras (form t s z p) t z.code)
    (fun _ _ _ _ _ => postRaw _ _ _ _ _ _ _ _) h one

theorem postOutput (t : Tables30) (u : Run30) :
    extra (output t u) = extras (edit t u) t (hintsOf u.tape).code :=
  postSig t (beforeBranch u) ⟨(startsOf u).active,0⟩ (hintsOf u.tape) rfl

end
end T30.Search.Packed
