module
public import T30.RedGate
public import T30.GenChunk
@[expose] public section
noncomputable section
namespace G16.Red
open Speed Lanes
def child (d : Trial.Tape) (h : Nat → Nat) (r i b : Nat) :=
  remit d (h i) (Speed.field (Nat.shiftRight r (at64 (h i) 28)) (Nat.mul (d.atId i).n 96) 0) i b

theorem case8 {d : Trial.Tape} {h : Nat → Nat} {r i : Nat}
    (a : (d.atId i).reject = false) (z : (d.atId i).split = true)
    (g0 : child d h r i 0 = true) (g1 : child d h r i 1 = true)
    (g2 : child d h r i 2 = true) (g3 : child d h r i 3 = true)
    (g4 : child d h r i 4 = true) (g5 : child d h r i 5 = true)
    (g6 : child d h r i 6 = true) (g7 : child d h r i 7 = true) :
    Trial.Chunk (sends d h r) i 1 := by
  have e : sends d h r i = true := by
    change Trial.Unit.onBoxes (d.atId i) (child d h r i) = true
    rw [Trial.Unit.onBoxes,if_neg (by simp [a]),if_pos z]
    simp only [every,g0,g1,g2,g3,g4,g5,g6,g7,Bool.and_self]
  exact ⟨Bool.and_eq_true_iff.mpr ⟨rfl,e⟩⟩
end G16.Red

noncomputable section
namespace G16.Red
open Speed Lanes
structure Transfer where
  n : Nat
  T : Nat
  I : Nat
  R : Nat
  m : Nat

def transfer (d : Trial.Tape) (i b : Nat) :=
  let t := d.atId i
  let c := d.atId (t.to b - 1)
  Transfer.mk t.n t.T c.I c.T c.n

def Transfer.eval (e : Transfer) (k : Nat) := Scatter.packed e.n e.T k e.I e.R e.m
def Transfer.l (e : Transfer) :=
  let u := Nat.div e.m 2
  Transfer.mk e.n e.T (Scatter.front 16 u e.I) (Scatter.front 96 u e.R) u
def Transfer.r (e : Transfer) :=
  let u := Nat.div e.m 2
  Transfer.mk e.n e.T (Scatter.tail 16 u e.I) (Scatter.tail 96 u e.R) (Nat.sub e.m u)
theorem Transfer.join {e : Transfer} {k a b : Nat}
    (big : Nat.ble e.m 96 = false) (x : e.l.eval k = a) (y : e.r.eval k = b) :
    e.eval (k+1) = Nat.lor b a := by
  rw [← x,← y,Transfer.eval,Scatter.packed,if_neg (by simp [big])]
  rfl

def paidChild (d : Trial.Tape) (hint : Nat → Nat) (r i b e : Nat) :=
  let t := d.atId i
  let a := hint i
  let Q := Speed.field (Nat.shiftRight r (at64 a 28)) (Nat.mul t.n 96) 0
  let k := t.to b
  let y := if (at64 a 27).testBit b then
    G16.Red.verdict d.f (shared d.f t.a.N d.W t.a.V t.a.B t.n t.T) a Q b
    else Lanes.verdict d.f d.W t.a b t.n t.T
  let c := d.atId (k-1)
  !Nat.beq k 0 && (Nat.ble k i && Nat.beq c.coord t.coord && proper t.a c.a b &&
    (!e.testBit 0 && Nat.beq (Nat.lor y e) (F.high t.n)))

theorem checkedChild {d : Trial.Tape} {hint : Nat → Nat} {r i b e : Nat}
    (h : (transfer d i b).eval 12 = e) (p : paidChild d hint r i b e = true) :
    child d hint r i b = true := by
  subst e
  unfold paidChild at p
  dsimp only at p
  rw [Bool.and_eq_true,Bool.not_eq_true'] at p
  unfold child remit
  dsimp only
  rw [if_neg (Bool.eq_false_iff.mp p.1)]
  exact p.2

theorem case1 {d : Trial.Tape} {h : Nat → Nat} {r i : Nat}
    (a : (d.atId i).reject = false) (z : (d.atId i).split = false)
    (g : child d h r i 8 = true) : Trial.Chunk (sends d h r) i 1 := by
  have e : sends d h r i = true := by
    change Trial.Unit.onBoxes (d.atId i) (child d h r i) = true
    rw [Trial.Unit.onBoxes,if_neg (by simp [a]),if_neg (by simp [z])]
    exact g
  exact ⟨Bool.and_eq_true_iff.mpr ⟨rfl,e⟩⟩
end G16.Red
