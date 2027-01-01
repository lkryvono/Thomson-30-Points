module
meta import T30Reader
public import T30.Twin.FitSweep
public import T30.Twin.Cover

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T30.Twin.Search.Packed
noncomputable section

theorem cleanTrim (s : State30) : Clean (trim30 s) := by
  intro c
  rw [trim_col]
  change Supported s.active _
  intro j hj
  rw [Nat.testBit_and,hj,Bool.false_and]

variable {t : Tables30} {s : Run30} {b : Size30} {d : Data30}

theorem checkedLevel (ok : tw_check30 t b d = 0) {n : Nat} (hn : n≤b.levels) :
    (tw_levels30 t d n).frontier.bad=0 := by
  have ended : end30 (tw_levels30 t d b.levels) b.slots = 0 := (Nat.or_eq_zero_iff.mp ok).1
  have last : (tw_levels30 t d b.levels).frontier.bad = 0 :=
    (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp ended).1).2
  suffices ∀ m k, (tw_levels30 t d m).frontier.bad=0 → k≤m → (tw_levels30 t d k).frontier.bad=0 from
    this _ _ last hn
  intro m
  induction m with
  | zero =>
    intro k c h
    exact (show k=0 by omega).symm ▸ c
  | succ m ih =>
    intro k c h
    by_cases q : k=m+1
    · exact q.symm ▸ c
    exact ih k (layerOK (s:=tw_levels30 t d m) (t:=t) c).1 (by omega)

theorem cleanBefore (ok : tw_check30 t b d = 0) {n : Nat} (hn : n<b.levels) :
    let s := tw_levels30 t d n
    (output t s).bad = 0 ∧ Clean (beforeBranch s) := by
  let s := tw_levels30 t d n
  obtain ⟨parent,checked,start⟩ := layerOK (s:=s) (t:=t) (checkedLevel ok hn)
  have old : Clean s.frontier := by
    unfold s at *
    cases n with
    | zero => exact cleanRoot _
    | succ k =>
      exact ((after_tracks t (tw_levels30 t d k) parent).2 (cleanTrim _)).1
  have tr := fill_ok (startsOf s) (Words.rep (hintsOf s.tape).width) (spreadCount s.tape)
  have ck : (beforeBranch s).bad = 0 :=
    branch_sticky t (beforeBranch s) (hintsOf s.tape) ⟨(startsOf s).active,0⟩ checked
  exact ⟨checked,((tr ck).2 (start old)).1⟩

theorem inputFits (ok : (output t s).bad=0) (cl : Clean (beforeBranch s)) :
    FitsInput (edit t s) := by
  let z := hintsOf s.tape
  let u := beforeBranch s
  have C : Controls t u z ⟨(startsOf s).active,0⟩ := controls_ok _ _ _ _ rfl ok
  have colOK (x : Col) : FitsWord z.width (col u x) := by
    apply fitsOf
    intro k hk
    apply cl x
    change u.active.testBit k = false
    rw [C.active]
    exact noHigh (repeatSmall z.width (by decide : 4294967295 < 4294967296)) hk
  constructor
  · intro j
    rw [rows]
    split
    · exact colOK _
    · exact fitZero _
  · intro g
    unfold Edit.L
    split
    · exact colOK .l4
    · exact colOK .l5
    · exact colOK .l6
    · exact colOK .l7
    · exact colOK .q30
    · exact fitZero _
  · have x : FitsWord z.width z.todo := wordMask _
    exact fitAnd x _

end
end T30.Twin.Search.Packed
