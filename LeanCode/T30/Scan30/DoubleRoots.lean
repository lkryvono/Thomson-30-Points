module
public import T30.Scan30.DoubleEnd
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

/-!
# All rows of degrees around the centre at once

`walk` runs through all rows of degrees around a centre of degree `n` that the class admits, in lexicographic order,
with few operations on whole numbers for a row. A row that is not the least of its rotations and reflections is passed
over. For every other row the list `E` names a block and a place in the block, and the header of the row is compared
with the header at that place. `roots` turns the finished run into the statement `Result` of the class.
-/

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000
open T30.Search T30.Twin.Search T30.Twin.Search.Packed T30.Twin.Search.Packed.Wild T30.Twin.Search.Packed.Relay
namespace T30.Twin.Search.Packed.Pilot.Batch
noncomputable section
open Wheel

/-! ## Rows as whole numbers -/

def pk (w : List Nat) := w.foldl (fun u x => u*8+(x-4)) 0

theorem pkFrom (v : List Nat) (a : Nat) : v.foldl (fun u x => u*8+(x-4)) a = a*8^v.length+pk v := by
  induction v generalizing a with
  | nil => simp [pk]
  | cons x v ih =>
    unfold pk
    rw [List.foldl_cons,List.foldl_cons,ih,ih (0*8+(x-4)),List.length_cons,Nat.pow_succ]
    ring

theorem pkAppend (u v : List Nat) : pk (u++v) = pk u*8^v.length+pk v := by
  unfold pk
  rw [List.foldl_append,pkFrom]
  rfl

theorem pkCons (x : Nat) (v : List Nat) : pk (x::v) = (x-4)*8^v.length+pk v := by
  have h := pkAppend [x] v
  simpa [pk] using h

theorem pkSnoc (x : Nat) (v : List Nat) : pk (v++[x]) = pk v*8+(x-4) := by
  have h := pkAppend v [x]
  simpa [pk] using h

theorem pkLt (v : List Nat) (b : ∀ x∈v, x≤8) : pk v < 8^v.length := by
  induction v with
  | nil => simp [pk]
  | cons x v ih =>
    have h := ih fun y m => b y (List.mem_cons_of_mem _ m)
    have hx := b x (List.mem_cons_self ..)
    rw [pkCons,List.length_cons,Nat.pow_succ]
    have : (x-4)*8^v.length ≤ 4*8^v.length := Nat.mul_le_mul_right _ (by omega)
    omega

theorem keyFrom (v : List Nat) (a : Nat) : v.foldl (fun u x => u*6+(x-3)) a = a*6^v.length+key v := by
  induction v generalizing a with
  | nil => simp [key]
  | cons x v ih =>
    unfold key
    rw [List.foldl_cons,List.foldl_cons,ih,ih (0*6+(x-3)),List.length_cons,Nat.pow_succ]
    ring

theorem keyCons (x : Nat) (v : List Nat) : key (x::v) = (x-3)*6^v.length+key v := by
  have h := keyFrom v (0*6+(x-3))
  unfold key at *
  rw [List.foldl_cons,h]
  ring

theorem keyLt (v : List Nat) (b : ∀ x∈v, x≤8) : key v < 6^v.length := by
  induction v with
  | nil => simp [key]
  | cons x v ih =>
    have h := ih fun y m => b y (List.mem_cons_of_mem _ m)
    have hx := b x (List.mem_cons_self ..)
    rw [keyCons,List.length_cons,Nat.pow_succ]
    have : (x-3)*6^v.length ≤ 5*6^v.length := Nat.mul_le_mul_right _ (by omega)
    omega

theorem order (u v : List Nat) (len : u.length=v.length) (bu : ∀ x∈u, x∈Prefix.allowed)
    (bv : ∀ x∈v, x∈Prefix.allowed) (h : pk v < pk u) : key v < key u := by
  have top (b : Nat) (h : b∈Prefix.allowed) : 4≤b ∧ b≤8 := by simp [Prefix.allowed] at h;omega
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => simp at len
    | cons y v =>
      have e : u.length=v.length := by simpa using len
      have b1 := top _ (bu x (List.mem_cons_self ..))
      have b2 := top _ (bv y (List.mem_cons_self ..))
      have cu : ∀ z∈u, z∈Prefix.allowed := fun z m => bu z (List.mem_cons_of_mem _ m)
      have cv : ∀ z∈v, z∈Prefix.allowed := fun z m => bv z (List.mem_cons_of_mem _ m)
      have pu := pkLt u fun z m => (top z (cu z m)).2
      have kv := keyLt v fun z m => (top z (cv z m)).2
      rw [pkCons,pkCons,e] at h
      rw [keyCons,keyCons,e]
      rw [e] at pu
      rcases Nat.lt_trichotomy x y with a|a|a
      · have : (x-4+1)*8^v.length ≤ (y-4)*8^v.length := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul,Nat.one_mul] at this
        omega
      · subst y
        have := ih v e cu cv (by omega)
        omega
      · have : (y-3+1)*6^v.length ≤ (x-3)*6^v.length := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul,Nat.one_mul] at this
        omega

theorem rotate (w : List Nat) (b : ∀ x∈w, x≤8) (r : Nat) (hr : r≤w.length) :
    (pk w*(8^w.length+1)) >>> (3*(w.length-r)) % 8^w.length = pk (w.drop r++w.take r) := by
  have hn : w.length = r+(w.length-r) := by omega
  have e : pk w = pk (w.take r)*8^(w.length-r)+pk (w.drop r) := by
    have h := pkAppend (w.take r) (w.drop r)
    rwa [List.take_append_drop,List.length_drop] at h
  have la : pk (w.take r) < 8^r := by
    have h := pkLt (w.take r) fun x m => b x (List.mem_of_mem_take m)
    rwa [List.length_take,Nat.min_eq_left hr] at h
  have lb : pk (w.drop r) < 8^(w.length-r) := by
    have h := pkLt (w.drop r) fun x m => b x (List.mem_of_mem_drop m)
    rwa [List.length_drop] at h
  rw [pkAppend,List.length_take,Nat.min_eq_left hr,Nat.shiftRight_eq_div_pow,Nat.pow_mul,show 2^3=8 from rfl]
  generalize pk (w.take r) = a at *
  generalize pk (w.drop r) = d at *
  generalize pk w = p at *
  have pw : 8^w.length = 8^r*8^(w.length-r) := by rw [←Nat.pow_add];congr 1
  have pos : 0<8^(w.length-r) := Nat.pow_pos (by decide)
  have q : p*(8^w.length+1) = (p*8^r+a)*8^(w.length-r)+d := by
    rw [pw]
    calc p*(8^r*8^(w.length-r)+1) = p*8^r*8^(w.length-r)+p := by ring
      _ = p*8^r*8^(w.length-r)+(a*8^(w.length-r)+d) := by rw [←e]
      _ = _ := by ring
  rw [q,Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt lb,Nat.zero_add]
  have s : p*8^r+a = (d*8^r+a)+8^w.length*a := by rw [pw,e];ring
  rw [s,Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  rw [pw]
  have : (d+1)*8^r ≤ 8^(w.length-r)*8^r := Nat.mul_le_mul_right _ lb
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (8^(w.length-r))] at this
  omega

theorem turnLeft (w : List Nat) (n r : Nat) (hn : n=4 ∨ n=5 ∨ n=7 ∨ n=8) (len : w.length=n) (hr : r≤n) :
    ∃ i b, i<n ∧ turn w i b = w.drop r++w.take r := by
  refine ⟨if r=n then 0 else r,false,by split <;> omega,?_⟩
  rcases hn with rfl|rfl|rfl|rfl
  · match w,len with | [_,_,_,_],_ => interval_cases r <;> simp [turn,List.range_succ]
  · match w,len with | [_,_,_,_,_],_ => interval_cases r <;> simp [turn,List.range_succ]
  · match w,len with | [_,_,_,_,_,_,_],_ => interval_cases r <;> simp [turn,List.range_succ]
  · match w,len with | [_,_,_,_,_,_,_,_],_ => interval_cases r <;> simp [turn,List.range_succ]

theorem turnRight (w : List Nat) (n r : Nat) (hn : n=4 ∨ n=5 ∨ n=7 ∨ n=8) (len : w.length=n) (hr : r≤n) :
    ∃ i b, i<n ∧ turn w i b = w.reverse.drop r++w.reverse.take r := by
  refine ⟨if r=n then n-1 else n-1-r,true,by split <;> omega,?_⟩
  rcases hn with rfl|rfl|rfl|rfl
  · match w,len with | [_,_,_,_],_ => interval_cases r <;> simp [turn,List.range_succ]
  · match w,len with | [_,_,_,_,_],_ => interval_cases r <;> simp [turn,List.range_succ]
  · match w,len with | [_,_,_,_,_,_,_],_ => interval_cases r <;> simp [turn,List.range_succ]
  · match w,len with | [_,_,_,_,_,_,_,_],_ => interval_cases r <;> simp [turn,List.range_succ]

/-- Is `p` at most the rotation of `x` by each of the numbers 0 to 7 (mod `n`)? `m1` is `8^n+1`, `m` is `8^n`. -/
noncomputable def turns (n m1 m p x : Nat) : Bool :=
  tap (Nat.mul x m1) fun y =>
  bif Nat.ble p (Nat.mod (Nat.shiftRight y (Nat.mul 3 (Nat.mod 1 n))) m) then
  bif Nat.ble p (Nat.mod (Nat.shiftRight y (Nat.mul 3 (Nat.mod 2 n))) m) then
  bif Nat.ble p (Nat.mod (Nat.shiftRight y (Nat.mul 3 (Nat.mod 3 n))) m) then
  bif Nat.ble p (Nat.mod (Nat.shiftRight y (Nat.mul 3 (Nat.mod 4 n))) m) then
  bif Nat.ble p (Nat.mod (Nat.shiftRight y (Nat.mul 3 (Nat.mod 5 n))) m) then
  bif Nat.ble p (Nat.mod (Nat.shiftRight y (Nat.mul 3 (Nat.mod 6 n))) m) then
  bif Nat.ble p (Nat.mod (Nat.shiftRight y (Nat.mul 3 (Nat.mod 7 n))) m) then
  Nat.ble p (Nat.mod (Nat.shiftRight y 0) m) else false else false else false else false else false else false else false

theorem turnsOf {n m1 m p x : Nat} (pos : 0<n)
    (h : ∀ r, r<n → p ≤ (x*m1) >>> (3*r) % m) : turns n m1 m p x=true := by
  have k (r : Nat) : Nat.ble p (Nat.mod (Nat.shiftRight (Nat.mul x m1) (Nat.mul 3 (Nat.mod r n))) m)=true :=
    Nat.ble_eq.mpr (h (r%n) (Nat.mod_lt _ pos))
  have z : Nat.ble p (Nat.mod (Nat.shiftRight (Nat.mul x m1) 0) m)=true := Nat.ble_eq.mpr (h 0 pos)
  unfold turns
  rw [taps,k,k,k,k,k,k,k,z]
  rfl

theorem turnsLeast {n : Nat} {w : List Nat} (hn : n=4 ∨ n=5 ∨ n=7 ∨ n=8) (len : w.length=n)
    (b : ∀ x∈w, x∈Prefix.allowed) (ok : unique w=true) :
    turns n (8^n+1) (8^n) (pk w) (pk w)=true ∧ turns n (8^n+1) (8^n) (pk w) (pk w.reverse)=true := by
  have top (x : Nat) (h : x∈w) : x≤8 := by have := b x h;simp [Prefix.allowed] at this;omega
  have least {v : List Nat} (h : ∃ i b, i<n ∧ turn w i b = v) (lv : w.length=v.length)
      (bv : ∀ x∈v, x∈Prefix.allowed) : pk w ≤ pk v := by
    obtain ⟨i,c,hi,rfl⟩ := h
    have a := List.all_eq_true.mp ok i (List.mem_range.mpr (by omega))
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at a
    have k : key w ≤ key (turn w i c) := by cases c <;> [exact a.1;exact a.2]
    apply Nat.le_of_not_lt
    intro z
    exact Nat.not_lt_of_ge k (order _ _ lv b bv z)
  constructor
  all_goals
    apply turnsOf (by omega)
    intro r hr
  · have z := rotate w top (n-r) (by omega)
    rw [len,show n-(n-r)=r by omega] at z
    change pk w ≤ (pk w*(8^n+1)) >>> (3*r) % 8^n
    rw [z]
    refine least (turnLeft w n (n-r) hn len (by omega)) (by simp;omega) ?_
    intro x m
    rcases List.mem_append.mp m with m|m
    · exact b x (List.mem_of_mem_drop m)
    · exact b x (List.mem_of_mem_take m)
  · have z := rotate w.reverse (fun x m => top x (List.mem_reverse.mp m)) (n-r) (by simp;omega)
    rw [List.length_reverse,len,show n-(n-r)=r by omega] at z
    change pk w ≤ (pk w.reverse*(8^n+1)) >>> (3*r) % 8^n
    rw [z]
    refine least (turnRight w n (n-r) hn len (by omega)) (by simp;omega) ?_
    intro x m
    rcases List.mem_append.mp m with m|m
    · exact b x (List.mem_reverse.mp (List.mem_of_mem_drop m))
    · exact b x (List.mem_reverse.mp (List.mem_of_mem_take m))

/-! ## The header grows by one bit for a letter -/

theorem letter (n x : Nat) (w : List Nat) (j : Nat) :
    (n::(w++[x]))[j]?.getD 0 = if j=w.length+1 then x else (n::w)[j]?.getD 0 := by
  rw [←List.cons_append]
  by_cases l : j<(n::w).length
  · rw [List.getElem?_append_left l,if_neg (by simp only [List.length_cons] at l;omega)]
  · rw [List.getElem?_append_right (by omega)]
    simp only [List.length_cons] at l ⊢
    split
    · rename_i o
      rw [o,Nat.sub_self];rfl
    · rw [List.getElem?_eq_none (l:=[x]) (by simp only [List.length_cons,List.length_nil];omega),
        List.getElem?_eq_none (l:=n::w) (by simp only [List.length_cons];omega)]

theorem void (n : Nat) (w : List Nat) {j : Nat} (h : w.length<j) : (n::w)[j]?.getD 0 = 0 := by
  rw [List.getElem?_eq_none (l:=n::w) (by simp only [List.length_cons];omega)];rfl

theorem headerSnoc (n x : Nat) (w : List Nat) (hx : 4≤x ∧ x<8) (hw : w.length+1<32) :
    header n (w++[x]) = Nat.lor (header n w) (Nat.shiftLeft 1 (Nat.add (32*(x+31)) (w.length+1))) := by
  apply Nat.eq_of_testBit_eq
  intro b
  change _ = (header n w ||| 1<<<(32*(x+31)+(w.length+1))).testBit b
  rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
  by_cases h : b<1280
  · have e : b = 32*(b/32)+b%32 := by omega
    have hj : b%32<32 := by omega
    generalize b/32 = c at *
    generalize b%32 = j at *
    subst e
    have hc : c<40 := by omega
    rw [headerAt _ _ _ _ hc hj,headerAt _ _ _ _ hc hj]
    unfold column
    rw [letter]
    by_cases o : j=w.length+1
    · rw [if_pos o,void n w (by omega)]
      by_cases u : c=30
      · rw [if_pos u,if_pos u,decide_eq_false (by omega : ¬x=8),decide_eq_false (by omega : ¬0=8),decide_eq_false (by omega : ¬32*(x+31)+(w.length+1)=32*c+j)];rfl
      rw [if_neg u,if_neg u]
      by_cases v : c<35
      · rw [if_pos v,if_pos v,decide_eq_false (by omega : ¬32*(x+31)+(w.length+1)=32*c+j),Bool.or_false]
      rw [if_neg v,if_neg v]
      by_cases d : c<39
      · rw [if_pos d,if_pos d,decide_eq_false (by omega : ¬0=c-31),Bool.false_or]
        apply decide_eq_decide.mpr
        omega
      · rw [if_neg d,if_neg d,decide_eq_false (by omega : ¬32*(x+31)+(w.length+1)=32*c+j),Bool.or_false]
    · rw [if_neg o,decide_eq_false (by omega : ¬32*(x+31)+(w.length+1)=32*c+j),Bool.or_false]
  · rw [decide_eq_false (by omega),Bool.or_false]
    unfold header
    rw [collectHigh _ _ _ (by omega),collectHigh _ _ _ (by omega)]

theorem headerEight (n : Nat) (w : List Nat) (hw : w.length+1<32) :
    header n (w++[8]) = Nat.lor (header n w) (Nat.shiftLeft 1 (Nat.add 960 (w.length+1))) := by
  apply Nat.eq_of_testBit_eq
  intro b
  change _ = (header n w ||| 1<<<(960+(w.length+1))).testBit b
  rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
  by_cases h : b<1280
  · have e : b = 32*(b/32)+b%32 := by omega
    have hj : b%32<32 := by omega
    generalize b/32 = c at *
    generalize b%32 = j at *
    subst e
    have hc : c<40 := by omega
    rw [headerAt _ _ _ _ hc hj,headerAt _ _ _ _ hc hj]
    unfold column
    rw [letter]
    by_cases o : j=w.length+1
    · rw [if_pos o,void n w (by omega)]
      by_cases u : c=30
      · rw [if_pos u,if_pos u,decide_eq_true (by omega : 8=8),decide_eq_false (by omega : ¬0=8),decide_eq_true (by omega)];rfl
      rw [if_neg u,if_neg u,decide_eq_false (by omega : ¬960+(w.length+1)=32*c+j),Bool.or_false]
      by_cases v : c<35
      · rw [if_pos v,if_pos v]
      rw [if_neg v,if_neg v]
      by_cases d : c<39
      · rw [if_pos d,if_pos d,decide_eq_false (by omega : ¬0=c-31),decide_eq_false (by omega : ¬8=c-31)]
      · rw [if_neg d,if_neg d]
    · rw [if_neg o,decide_eq_false (by omega : ¬960+(w.length+1)=32*c+j),Bool.or_false]
  · rw [decide_eq_false (by omega),Bool.or_false]
    unfold header
    rw [collectHigh _ _ _ (by omega),collectHigh _ _ _ (by omega)]

end
end T30.Twin.Search.Packed.Pilot.Batch
end
