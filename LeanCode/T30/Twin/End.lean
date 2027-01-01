module
meta import T30Reader
public import T30.Twin.Bridge
public import T30.Twin.Local

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T30.Twin.Search

-- Make the frontier meaning invariant under the unused price lane.
def payload (s : State30) (i : Nat) (c : Col) (j : Fin 32) : Bool :=
  match c with
  | .lane => false
  | _ => (col s c).testBit (32*i+j.val)

abbrev Meaning := (Col → Fin 32 → Bool) → Prop

def Subsumes (P : Meaning) (s : State30) : Prop :=
  Clean s ∧ ∃ i, Live s.active i ∧ P (payload s i)

theorem payload_same {s u : State30} {i k : Nat} (h : Same s i u k) :
    payload s i = payload u k := by
  funext c j
  have one := h c j.val j.isLt
  cases c <;> first | exact one | rfl

theorem Tracks.carries {P : Meaning} {s u : State30} (h : Tracks s u) (ok : u.bad = 0)
    (x : Subsumes P s) : Subsumes P u := by
  obtain ⟨cl,i,live,meaning⟩ := x
  obtain ⟨cl',f⟩ := (h ok).2 cl
  obtain ⟨k,live',same⟩ := f i live
  exact ⟨cl',k,live',payload_same same ▸ meaning⟩

theorem fill_fixed (s : State30) (a n i : Nat) (hi : Live s.active i) :
    Live (fill30 s a n).active i ∧ Same s i (fill30 s a n) i := by
  induction n with
  | zero => exact ⟨hi,fun _ _ _ => rfl⟩
  | succ n ih =>
    let r := fill30 s a n
    let p : Move30 := ⟨a,Nat.shiftLeft 32 n⟩
    change Live (spread30 r p).active i ∧ Same s i (spread30 r p) i
    have old : Live r.active i := ih.1
    constructor
    · change Live (copied r.active p.mask p.distance r.active) i
      intro j hj
      simp [copied,old _ hj]
    · intro c j hj
      rw [ih.2 c j hj,fill_col]
      change (col r c).testBit _ = (copied r.active _ _ (col r c)).testBit _
      simp [copied,old _ hj]

theorem trim_col (s : State30) (c : Col) :
    col (trim30 s) c = s.active &&& (match c with | .lane => 0 | _ => col s c) := by
  cases c <;> first | rfl | exact (Nat.and_zero s.active).symm

theorem trim_covers {s : State30} {P : Meaning}
    (h : ∃ k, Live s.active k ∧ P (payload s k)) : Subsumes P (trim30 s) := by
  obtain ⟨k,live,hk⟩ := h
  refine ⟨?_,k,live,?_⟩
  · intro c
    rw [trim_col]
    change Supported s.active _
    intro b hb
    simp [hb]
  · have eq : payload (trim30 s) k = payload s k := by
      funext c j
      have hh := live j.val j.isLt
      have key := congrArg (fun x : Nat => x.testBit (32*k+j.val)) (trim_col s c)
      simp only [Nat.testBit_and,hh,Bool.true_and] at key
      cases c <;> first | exact key | rfl
    rwa [eq]

-- The sticky error path is inside the actual gate definition.
theorem branch_sticky (t : Tables30) (s : State30) (h : Hints30) (p : Move30)
    (ok : (tw_branch30 t s h p).bad = 0) : s.bad = 0 := by
  let takeLeft {a b : Nat} (r : Nat.lor a b = 0) : a = 0 := (Nat.or_eq_zero_iff.mp r).1
  let takeRight {a b : Nat} (r : Nat.lor a b = 0) : b = 0 := (Nat.or_eq_zero_iff.mp r).2
  exact takeLeft (takeRight (takeLeft (takeLeft (takeLeft (takeLeft (takeLeft (takeLeft
    (takeLeft (takeLeft (takeLeft (takeLeft (takeLeft ok))))))))))))

noncomputable section
-- Logical projections of the intermediate values of tw_step30, for rewriting.
def hintsOf (v : Nat) : Hints30 :=
  let w := Nat.land v 65535
  let o := ones30 w
  let a := Nat.mul o 4294967295
  let bits := Nat.shiftLeft w 5
  let x := Nat.shiftRight v 32
  let x₁ := Nat.shiftRight x bits
  let x₂ := Nat.shiftRight x₁ bits
  let x₃ := Nat.shiftRight x₂ bits
  ⟨w,o,Nat.land x a,Nat.land x₁ a,Nat.land x₂ a,Nat.land x₃ a⟩

def spreadCount (v : Nat) := Nat.land (Nat.shiftRight v 20) 15
def startsOf (s : Run30) :=
  let h := hintsOf s.tape
  up30 s.frontier h.one (Nat.shiftRight h.code 8) (Nat.land (Nat.shiftRight s.tape 16) 15)
def beforeBranch (s : Run30) :=
  fill30 (startsOf s) (Nat.mul (hintsOf s.tape).one 4294967295) (spreadCount s.tape)
def output (t : Tables30) (s : Run30) :=
  tw_branch30 t (beforeBranch s) (hintsOf s.tape) ⟨(startsOf s).active,0⟩

theorem before_tracks (s : Run30) : Tracks s.frontier (startsOf s) :=
  up_ok _ _ _ _

theorem after_tracks (t : Tables30) (s : Run30) :
    Tracks (trim30 (output t s)) (tw_step30 t s).frontier :=
  down_ok (trim30 (output t s)) (hintsOf s.tape).width
    (Nat.shiftRight (hintsOf s.tape).code 20) (Nat.land (Nat.shiftRight s.tape 24) 15)

-- Each anchor must produce a matching child. Local child completeness and
-- the two external payment arguments enter independently.
def LocalCover (P : Meaning) (s : Run30) (z : State30) :=
  ∀ i, Live (startsOf s).active i → P (payload (beforeBranch s) i) →
    ∃ k, P (payload z k) ∧ (Live z.active k ∨ Live z.paid k ∨ Live z.dying k)

def NoPayment (P : Meaning) (z : State30) (mask : Nat) :=
  ∀ k, P (payload z k) → Live mask k → False

theorem propagate {P : Meaning} {s : Run30} {t : Tables30}
    (ok : (tw_step30 t s).frontier.bad = 0)
    (localCover : LocalCover P s (output t s))
    (fold : NoPayment P (output t s) (output t s).paid)
    (star : NoPayment P (output t s) (output t s).dying) :
    s.frontier.bad = 0 ∧ (Subsumes P s.frontier → Subsumes P (tw_step30 t s).frontier) := by
  have ok₁ : (output t s).bad = 0 := ((after_tracks t s) ok).1
  have ok₂ : (startsOf s).bad = 0 :=
    (fill_ok (startsOf s) (Nat.mul (hintsOf s.tape).one 4294967295) (spreadCount s.tape)
      (branch_sticky t (beforeBranch s) (hintsOf s.tape) ⟨(startsOf s).active,0⟩ ok₁)).1
  refine ⟨(before_tracks s ok₂).1,fun old => ?_⟩
  obtain ⟨_,i,live,pt⟩ := (before_tracks s).carries ok₂ old
  have fixed : Same (startsOf s) i (beforeBranch s) i :=
    (fill_fixed (startsOf s) (Nat.mul (hintsOf s.tape).one 4294967295)
      (spreadCount s.tape) i live).2
  obtain ⟨k,hk,h⟩ := localCover i live (payload_same fixed ▸ pt)
  apply (after_tracks t s).carries ok
  exact trim_covers ⟨k,h.resolve_right (fun x => x.elim (fold _ hk) (star _ hk)),hk⟩

-- Conditional block theorem. The residual proof obligations refer only to
-- one local branch and two kinds of retired child, with no route invariant.
theorem blockSound (P : Meaning) (t : Tables30) (b : Size30) (d : Data30)
    (ok : tw_check30 t b d = 0)
    (cover : ∀ n, n < b.levels → LocalCover P (tw_levels30 t d n) (output t (tw_levels30 t d n)))
    (fold : ∀ n, n < b.levels → let z := output t (tw_levels30 t d n); NoPayment P z z.paid)
    (star : ∀ n, n < b.levels → let z := output t (tw_levels30 t d n); NoPayment P z z.dying) :
    ¬ Subsumes P (root30 d.root) := by
  intro root
  have ended : end30 (tw_levels30 t d b.levels) b.slots = 0 := (Nat.or_eq_zero_iff.mp ok).1
  have last : (tw_levels30 t d b.levels).frontier.active = 0 ∧
      (tw_levels30 t d b.levels).frontier.bad = 0 :=
    Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp ended).1
  have inv : ∀ n, n ≤ b.levels → (tw_levels30 t d n).frontier.bad = 0 →
      Subsumes P (tw_levels30 t d n).frontier := by
    intro n
    induction n with
    | zero => exact fun _ _ => root
    | succ n ih =>
      intro small checked
      have pair := propagate (s := tw_levels30 t d n) (t := t) checked
        (cover n small) (fold n small) (star n small)
      exact pair.2 (ih (Nat.le_of_succ_le small) pair.1)
  obtain ⟨_,i,live,_⟩ := inv _ (Nat.le_refl _) last.2
  have impossible := live 0 (by decide)
  rw [last.1,Nat.zero_testBit] at impossible
  contradiction

end
end T30.Twin.Search
