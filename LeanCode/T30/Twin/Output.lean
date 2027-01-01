module
meta import T30Reader
public import T30.Twin.Linear
public import T30.Twin.Trial
public import T30.Twin.Edit
public import T30.Twin.Keys

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 48000
namespace T30.Twin.Search.Packed
noncomputable section

def form (t : Tables30) (s : State30) (h : Hints30) (p : Move30) : Edit :=
  ⟨s,h.width,tw_leftEnd30 t s h p,h.b,Words.chosen h.width h.todo,Words.hole h.width h.code⟩

variable (t : Tables30) (s : State30) (w b x l c : Nat) (p : Move30)

theorem numbered (s : State30) : rows s 31 = 0 := rfl
def exposed (w a b c wh other qa qb ta tb : Nat) :=
  let lt := cut qa ta &&& wh
  let rt := cut tb qb &&& wh
  let tri := flip w (nz w (lt ^^^ rt))
  let ad := flip w (nz w (c &&& lt))
  let bd := flip w (nz w (c &&& rt))
  let single := cut wh ((a &&& flip w ad) ||| (b &&& flip w bd)) ||| c
  other ||| (single &&& flip w tri)

theorem exposedEq (d : Edit) : d.opened =
    exposed d.w d.a d.b d.c d.wh d.other (d.out d.a) (d.out d.b) (d.back d.a) (d.back d.b) := by
  kernel_rfl

theorem openSplit (A B C H : Nat) : tw_partopened t s (args w b x l c) p A B C H =
    exposed w A B C
      (tw_partwh t s (args w b x l c) p A B C H) (tw_partother t s (args w b x l c) p A B C H)
      (tw_partqa t s (args w b x l c) p A B C H) (tw_partqa t s (args w b x l c) p B B C H)
      (tw_partta t s (args w b x l c) p A B C H) (tw_partta t s (args w b x l c) p B B C H) := by
  have g := generalOpen t s w b x l c p A B C
      (tw_partwh t s (args w b x l c) p A B C H) (tw_partother t s (args w b x l c) p A B C H)
      (tw_partqa t s (args w b x l c) p A B C H) (tw_partqa t s (args w b x l c) p B B C H)
      (tw_partta t s (args w b x l c) p A B C H) (tw_partta t s (args w b x l c) p B B C H) 4294967295
  rewrite [nzEq,flipEq] at g
  exact g

theorem openPiece (A B C H : Nat) : tw_partopened t s (args w b x l c) p A B C H =
    (Edit.mk s w A B C H).opened := by
  rewrite [openSplit,stepwh,stepother,stepqa,stepqa,stepta,stepta,exposedEq]
  kernel_rfl

theorem openPlain : tw_pinopened t s (args w b x l c) p =
    (Edit.mk s w (tw_endPlain t s (args w b x l c) p) b (Words.chosen w x) (Words.hole w c)).opened := by
  rewrite [←openPiece t s w b x l c p]
  kernel_rfl
theorem openRaw :
    tw_pinopened t s (args w b x l c) p = (form t s (args w b x l c) p).opened := by
  unfold form
  rewrite [tw_endRestore]
  exact openPlain _ _ _ _ _ _ _ _
theorem upto {n : Nat} {P : Nat → Prop} (last : P n) (prior : ∀ j, j<n → P j) :
    ∀ j, j<n+1 → P j := by
  intro j hj
  by_cases q : j=n
  · exact q.symm ▸ last
  · exact prior j (by omega)

theorem putRaw (j : Nat) (hj : j<30) :
    rows (tw_branch30 t s (args w b x l c) p) j = (form t s (args w b x l c) p).put j := by
  unfold form
  rewrite [tw_smoothEq,tw_endRestore]
  revert j
  iterate 30
    apply upto
    · kernel_rfl
  intros
  omega

end
end T30.Twin.Search.Packed
