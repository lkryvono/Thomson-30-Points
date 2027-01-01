module
meta import T30Reader
public import T30.Twin.Output
public import T30.Twin.Open
public import T30.Twin.Peel

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T30.Twin.Search.Packed
noncomputable section

def edit (t : Tables30) (s : Run30) :=
  form t (beforeBranch s) (hintsOf s.tape) ⟨(startsOf s).active,0⟩

def openWord (t : Tables30) (s : Run30) :=
  tw_pinopened t (beforeBranch s) (hintsOf s.tape) ⟨(startsOf s).active,0⟩

variable {t : Tables30} {s : Run30} {i j c : Nat}

theorem reset (ok : (output t s).bad = 0) : revs (edit t s).w (edit t s).s 31 = 0 := by
  let z := hintsOf s.tape
  exact t30zero t (beforeBranch s) z.width z.b z.todo z.left z.code ⟨(startsOf s).active,0⟩ ok

theorem childPoint (ok : (output t s).bad = 0) (hi : i < (hintsOf s.tape).width) (hc : c<31)
    (pick : pickedAt s i c) : Point (edit t s).c i c := by
  let z := hintsOf s.tape
  have C : Controls t (beforeBranch s) z ⟨(startsOf s).active,0⟩ :=
    controls_ok _ _ _ _ rfl ok
  have sm : Small z.width z.todo := by
    apply smallFrom
    intro k hk
    have low := Words.low_bit hk (by decide : 31<32)
    have e := congrArg (fun x : Nat => x.testBit (32*k+31)) (xorOK C.safe)
    simp only [Nat.testBit_or,low,decide_false,Bool.false_or] at e
    exact e.symm
  exact chosenPoint sm hi hc pick

variable {v : View} {T : Target} {a b l r h : Nat}
theorem openSig (t : Tables30) (s : State30) (z : Hints30) (p : Move30) (one : z.one = ones30 z.width) :
    tw_pinopened t s z p = (form t s z p).opened := by
  obtain ⟨w,o,b,x,l,c⟩ := z
  change o=ones30 w at one
  subst o
  exact openRaw t s w b x l c p

theorem putSig (t : Tables30) (s : State30) (z : Hints30) (p : Move30) (one : z.one = ones30 z.width)
    (u : Nat) (hu : u<30) : rows (tw_branch30 t s z p) u = (form t s z p).put u := by
  obtain ⟨w,o,b,x,l,c⟩ := z
  change o=ones30 w at one
  subst o
  exact putRaw t s w b x l c p u hu

theorem translate {u u' i j : Nat} {P : Prop} (hu : u=u') (h : bit u' i j = true ↔ P) :
    bit u i j = true ↔ P := hu.symm ▸ h

theorem getFrame (hi : i < (hintsOf s.tape).width)
    (valid : Encoded t (payload (beforeBranch s) i) v) (ed : AtEdge v (edge t s i) a b l r h)
    (co : Corners T v a b l r c h) :
    Frame (edit t s) i t v a b l r h := by
  have ab := (valid.rows _ _).mp co.base
  have hl := (valid.holes _ _).mp ((ed.leftNeighbor l).mp rfl).1
  exact ⟨hi,valid,ed,ab.2.1,ab.1,hl.1⟩

theorem selectedEdit (ok : (output t s).bad = 0) (hi : i < (hintsOf s.tape).width)
    (valid : Encoded t (payload (beforeBranch s) i) v) (ed : AtEdge v (edge t s i) a b l r h)
    (co : Corners T v a b l r c h) (pick : pickedAt s i c) (hj : j<31) :
    (bit (openWord t s) i j = true ↔ Remains v a b l r c h j) ∧
    ∀ u, u<30 → (bit (rows (output t s) u) i j = true ↔
      v.dart u j ∨ a=u ∧ b=j ∨ b=u ∧ c=j ∨ c=u ∧ a=j) := by
  have f := getFrame (s:=s) (t:=t) hi valid ed co
  have point := childPoint (t:=t) (s:=s) ok hi co.corner.1 pick
  let z := hintsOf s.tape
  let p : Move30 := ⟨(startsOf s).active,0⟩
  constructor
  · have eq : openWord t s = (edit t s).opened :=
      openSig t (beforeBranch s) z p rfl
    exact translate eq <| f.openExact (reset (s:=s) (t:=t) ok) co.corner.1 point hj
  · intro u hu
    have eq : rows (output t s) u = (edit t s).put u :=
      putSig t (beforeBranch s) z p rfl u hu
    exact translate eq <| f.newDart co.corner.1 point (by omega : u<31) hj

end
end T30.Twin.Search.Packed
