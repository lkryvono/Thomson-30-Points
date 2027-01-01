module
meta import T30Reader
public import T30.Twin.After
public import T30.Twin.Build

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
abbrev30 "Stage.bin"
namespace T30.Twin.Search.Packed
noncomputable section
def threeM (w m x : Nat) := manyM w m (peel w x)
namespace Sim

def fresh (d : Sim) := nzM d.w d.m (d.next &&& d.c)
def split (d : Sim) := d.ad &&& d.bd &&& flipM d.w d.m d.fresh
def used (d : Sim) := d.U ||| d.c
def oneMore (d : Sim) :=
  d.a &&& d.ad ||| (d.b &&& d.bd) ||| (cut d.c d.fresh &&& (d.ad ||| d.bd))
def twoMore (d : Sim) := d.c &&& d.split
def D1 (d : Sim) := bump d.used d.oneMore d.D
def D2 (d : Sim) := bump d.used d.twoMore d.D1

def A (d : Sim) := d.nbr d.a ||| d.c
def B (d : Sim) := d.nbr d.b ||| d.c
def C (d : Sim) := d.nbr d.c ||| (d.a ||| d.b)
def badPair (d : Sim) (u v : Nat) := threeM d.w d.m (u &&& v)
def cross (d : Sim) (u point : Nat) :=
  let n := d.nbr (cut (u &&& d.C) point)
  d.badPair n u ||| d.badPair n d.C
def pairs (d : Sim) :=
  d.badPair d.A d.B ||| d.badPair d.A d.C ||| d.badPair d.B d.C |||
  (d.ad &&& d.cross d.A d.b) ||| (d.bd &&& d.cross d.B d.a)

def unknown (d : Sim) (t : Tables30) := d.missing t ||| (d.fresh &&& d.c)
def closed (d : Sim) (t : Tables30) := cut (d.unknown t) d.opened
def closure (d : Sim) (t : Tables30) (g : Nat) :=
  cut (d.closed t &&& d.D2 g) (if g<8 then d.D2 (g+1) else 0)
def initial (d : Sim) (t : Tables30) (g : Nat) := d.L g ||| d.closure t g
def remaining (d : Sim) (t : Tables30) (g : Nat) :=
  overM d.w d.m (ones30 d.w * classCount t g) (count d.w (d.initial t g))
def lower (d : Sim) (t : Tables30) (g : Nat) :=
  agg (g-4) (fun k => d.remaining t (k+4) &&& flipM d.w d.m (d.D2 (k+5)))
def need (d : Sim) (t : Tables30) (u : Sweep) (g : Nat) :=
  cut (u.rem &&& u.top &&& d.remaining t g) (d.lower t g)

def firstBad (d : Sim) (t : Tables30) :=
  let floor := d.opened ||| agg 5 (fun k => d.L (k+4) &&& d.D2 (k+4))
  d.pairs ||| (d.oneMore &&& d.D 8) ||| (d.twoMore &&& d.D1 8) |||
    cut (d.known t) floor ||| cut (d.closed t) (d.D2 4)
def init (d : Sim) (t : Tables30) : Sweep :=
  ⟨d.initial t,cut (d.unknown t) (d.closed t),(ones30 d.w*d.m),d.firstBad t⟩

def advance (d : Sim) (t : Tables30) (u : Sweep) (g : Nat) : Sweep :=
  let add := d.need t u g
  let label := u.lab g ||| add
  let pop := count d.w label
  let total := ones30 d.w * classCount t g
  let bad := if g<8 then u.bad ||| (add &&& d.D2 (g+1)) else u.bad
  ⟨(fun k => if k=g then label else u.lab k), cut u.rem add, cut u.top (overM d.w d.m total pop),
    bad ||| overM d.w d.m pop total⟩
def finish (d : Sim) (t : Tables30) :=
  d.advance t (d.advance t (d.advance t (d.advance t (d.advance t (d.init t) 8) 7) 6) 5) 4
def ceiling (d : Sim) (t : Tables30) :=
  (d.s.cap6 ||| cut (d.c &&& d.fresh) (d.free t 7 ||| d.free t 8)) &&& (d.finish t).rem
def reject (d : Sim) (t : Tables30) :=
  let u := d.finish t
  u.bad ||| (u.rem &&& u.top) ||| (flipM d.w d.m (nzM d.w d.m d.opened) &&& nzM d.w d.m (d.used ^^^ Words.allLabels d.w))
def tried (d : Sim) := nzM d.w d.m d.c
def dead (d : Sim) (t : Tables30) := d.tried &&& nzM d.w d.m (d.reject t &&& Words.low d.w)
def live (d : Sim) (t : Tables30) := cut d.tried (d.dead t)
def cont (d : Sim) (t : Tables30) (code : Nat) :=
  cut (d.live t) (spM d.w d.m code 4 ||| spM d.w d.m code 5)

end Sim

theorem sameSweep (d : Edit) (t : Tables30) : (Sim.mk d 4294967295).finish t = d.finish t := by kernel_rfl
theorem sameCeil (d : Edit) (t : Tables30) : (Sim.mk d 4294967295).ceiling t = d.ceiling t := by kernel_rfl
theorem sameCont (d : Edit) (t : Tables30) (c : Nat) :
    (Sim.mk d 4294967295).cont t c = d.cont t c := by kernel_rfl
end
end T30.Twin.Search.Packed
