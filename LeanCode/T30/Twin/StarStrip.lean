module
meta import T30Reader
public import T30.Twin.StarChecks

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T30.Twin.Search.Packed.Star
noncomputable section

-- A columnwise bit restriction that survives all the archive moves.
def BlankAt (j x : Nat) := ∀ i, bit x i j=false
namespace BlankAt
variable {x y j : Nat}
theorem left (a : BlankAt j x) (y : Nat) : BlankAt j (x &&& y) :=
  fun i => by simp only [bit,Nat.testBit_and,show x.testBit (32*i+j)=false from a i,Bool.false_and]
theorem right (x : Nat) (a : BlankAt j y) : BlankAt j (x &&& y) := Nat.and_comm y x ▸ a.left _
theorem join (a : BlankAt j x) (b : BlankAt j y) : BlankAt j (x ||| y) := by
  intro i
  simp only [bit,Nat.testBit_or,show x.testBit (32*i+j)=false from a i,
    show y.testBit (32*i+j)=false from b i,Bool.false_or]
theorem diff (a : BlankAt j x) (b : BlankAt j y) : BlankAt j (x ^^^ y) := by
  intro i
  simp only [bit,Nat.testBit_xor,show x.testBit (32*i+j)=false from a i,
    show y.testBit (32*i+j)=false from b i,Bool.false_xor]
theorem shiftL (a : BlankAt j x) (n : Nat) (hj : j<32) : BlankAt j (x <<< (32*n)) := by
  intro i
  rw [bit,Nat.testBit_shiftLeft]
  by_cases q : n≤i
  · rw [decide_eq_true (by omega),Bool.true_and,show 32*i+j-32*n=32*(i-n)+j by omega]
    exact a _
  rw [decide_eq_false (by omega),Bool.false_and]
theorem shiftR (a : BlankAt j x) (n : Nat) : BlankAt j (x >>> (32*n)) := by
  intro i
  rw [bit,Nat.testBit_shiftRight,show 32*n+(32*i+j)=32*(i+n)+j by omega]
  exact a _
end BlankAt

def Strip (s : State30) : Prop :=
  (∀ c, c<30 → BlankAt 31 (col s (qCol c))) ∧ (∀ j, 2≤j → j<32 → BlankAt j s.lane)

namespace Strip
variable {s : State30}
theorem transfer {r : State30} (h : Strip s)
    (q : ∀ c j, j<32 → BlankAt j (col s c) → BlankAt j (col r c)) : Strip r :=
  ⟨fun c hc => q _ _ (by decide) (h.1 c hc),fun j hj lt => q .lane j lt (h.2 j hj lt)⟩
theorem slideAt (h : Strip s) (b : Bool) (x n : Nat) :
    Strip (slide b s ⟨x,32*n⟩) := by
  apply h.transfer
  intro c j hj a
  have m := a.left (selected s.active x)
  rw [slide_col]
  apply (a.diff m).join
  cases b
  · exact m.shiftL _ hj
  · exact m.shiftR _
theorem spreadAt (h : Strip s) (x n : Nat) : Strip (spread30 s ⟨x,32*n⟩) := by
  apply h.transfer
  intro c j hj a
  rw [fill_col]
  exact a.join (BlankAt.right _ (a.shiftL n hj))
theorem save (h : Strip s) : Strip (take false s) := by
  apply h.transfer
  intro c j _ a
  rw [takeCol]
  exact BlankAt.right _ a

theorem iterate (n : Nat) (s : State30) (f : Nat → State30 → State30) (h : Strip s)
    (step : ∀ i r, Strip r → Strip (f i r)) :
    Strip (Nat.rec (motive := fun _ => State30) s f n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact step _ _ ih

theorem down (h : Strip s) (o z n : Nat) : Strip (down30 s o z n) := by
  apply iterate _ _ _ h
  intro i r q
  have a := q.slideAt true (Nat.mul (Nat.land o (Nat.shiftRight z i)) 4294967295) (2^i)
  rw [←Nat.shiftLeft_eq] at a
  exact a

theorem up (h : Strip s) (o z n : Nat) : Strip (up30 s o z n) := by
  apply iterate _ _ _ h
  intro j r q
  let i := n-j.succ
  have a := q.slideAt false (Nat.mul (Nat.land o (Nat.shiftRight z i)) 4294967295) (2^i)
  rw [←Nat.shiftLeft_eq] at a
  exact a

theorem fill (h : Strip s) (o n : Nat) : Strip (fill30 s o n) := by
  apply iterate _ _ _ h
  intro i r q
  have a := q.spreadAt o (2^i)
  rw [←Nat.shiftLeft_eq] at a
  exact a

end Strip
end
end T30.Twin.Search.Packed.Star
