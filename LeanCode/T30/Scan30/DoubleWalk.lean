module
public import T30.Scan30.DoubleRoots
public import Mathlib.Tactic.Convert

/-!
# The run through all rows of a centre

`walk` is the loop, `leaf` the test of one row, `Bin` the table of the blocks of a class. `rows` turns the finished run
into the statement `Result` of the class.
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

/-- Numbers of letters 4 to 8 that are left, the row and its reflection as whole numbers, the header, the place, the
number of the next entry. -/
abbrev Step := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

noncomputable def tie (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive:=fun _ => Nat) (f 0) (fun k _ => f (Nat.succ k)) n
theorem ties (k : Nat) (f : Nat → Nat) : tie k f = f k := by cases k <;> rfl

noncomputable def arm (c : Bool) (g : Nat → Nat) (s : Nat) : Nat := bif c then g s else s

noncomputable def arm4 (go : Nat → Step) (lo a b c d e p8 r h j k s : Nat) : Nat :=
  arm (Nat.ble lo 4 && Nat.ble 1 a) (fun s =>
    tie (Nat.lor h (Nat.shiftLeft 1 k)) fun h => go 4 (Nat.sub a 1) b c d e p8 r h (Nat.add j 1) s) s
noncomputable def arm5 (go : Nat → Step) (lo a b c d e p8 r h j k u s : Nat) : Nat :=
  arm (Nat.ble lo 5 && Nat.ble 1 b) (fun s =>
    tie (Nat.lor h (Nat.shiftLeft 1 (Nat.add 32 k))) fun h => tie (Nat.add r u) fun r =>
      go 5 a (Nat.sub b 1) c d e (Nat.add p8 1) r h (Nat.add j 1) s) s
noncomputable def arm6 (go : Nat → Step) (lo a b c d e p8 r h j k u s : Nat) : Nat :=
  arm (Nat.ble lo 6 && Nat.ble 1 c) (fun s =>
    tie (Nat.lor h (Nat.shiftLeft 1 (Nat.add 64 k))) fun h => tie (Nat.add r (Nat.mul 2 u)) fun r =>
      go 6 a b (Nat.sub c 1) d e (Nat.add p8 2) r h (Nat.add j 1) s) s
noncomputable def arm7 (go : Nat → Step) (lo a b c d e p8 r h j k u s : Nat) : Nat :=
  arm (Nat.ble lo 7 && Nat.ble 1 d) (fun s =>
    tie (Nat.lor h (Nat.shiftLeft 1 (Nat.add 96 k))) fun h => tie (Nat.add r (Nat.mul 3 u)) fun r =>
      go 7 a b c (Nat.sub d 1) e (Nat.add p8 3) r h (Nat.add j 1) s) s
noncomputable def arm8 (go : Nat → Step) (lo a b c d e p8 r h j u s : Nat) : Nat :=
  arm (Nat.ble lo 8 && Nat.ble 1 e) (fun s =>
    tie (Nat.lor h (Nat.shiftLeft 1 (Nat.add 960 j))) fun h => tie (Nat.add r (Nat.mul 4 u)) fun r => go 8 a b c d (Nat.sub e 1) (Nat.add p8 4) r h (Nat.add j 1) s) s

noncomputable def five (lo : Nat) (go : Nat → Step) : Step := fun a b c d e p r h j s =>
  tie (Nat.mul p 8) fun p8 => tie (Nat.shiftLeft 1 (Nat.mul 3 (Nat.sub j 1))) fun u => tie (Nat.add 1120 j) fun k =>
  tie (arm4 go lo a b c d e p8 r h j k s) fun s =>
  tie (arm5 go lo a b c d e p8 r h j k u s) fun s =>
  tie (arm6 go lo a b c d e p8 r h j k u s) fun s =>
  tie (arm7 go lo a b c d e p8 r h j k u s) fun s =>
  arm8 go lo a b c d e p8 r h j u s

noncomputable def walk (leaf : Nat → Nat → Nat → Nat → Nat) (lo k : Nat) : Step :=
  Nat.rec (motive:=fun _ => Step) (fun _ _ _ _ _ p r h _ s => leaf p r h s) (fun _ go => five lo fun _ => go) k

/-- What is known in the middle of the run: `q` is the row so far, last letter first. -/
structure Mid (n : Nat) (q w : List Nat) (a b c d e p r h j : Nat) : Prop where
  row : p = pk q.reverse
  back : r = pk q
  head : h = header n q.reverse
  place : j = q.length+1
  few : q.length+w.length<31
  good : ∀ x∈w, x∈Prefix.allowed
  four : (w.filter (· == 4)).length ≤ a
  five : (w.filter (· == 5)).length ≤ b
  six : (w.filter (· == 6)).length ≤ c
  seven : (w.filter (· == 7)).length ≤ d
  eight : (w.filter (· == 8)).length ≤ e

variable {n : Nat} {q w : List Nat} {a b c d e p r h j s lo : Nat}

theorem unit (q : List Nat) : Nat.shiftLeft 1 (Nat.mul 3 (Nat.sub (q.length+1) 1)) = 8^q.length := by
  change 1 <<< (3*(q.length+1-1)) = _
  rw [Nat.one_shiftLeft,Nat.add_sub_cancel,Nat.pow_mul]

theorem Mid.grow {x : Nat} (m : Mid n q (x::w) a b c d e p r h j) :
    Mid n (x::q) w (if x=4 then a-1 else a) (if x=5 then b-1 else b) (if x=6 then c-1 else c)
      (if x=7 then d-1 else d) (if x=8 then e-1 else e) (p*8+(x-4)) (r+(x-4)*8^q.length)
      (if x=8 then Nat.lor h (Nat.shiftLeft 1 (Nat.add 960 j)) else Nat.lor h (Nat.shiftLeft 1 (Nat.add (32*(x+31)) j))) (j+1) := by
  have hx := m.good x (List.mem_cons_self ..)
  have len := m.few
  rw [List.length_cons] at len
  simp only [Prefix.allowed,List.mem_cons,List.not_mem_nil,or_false] at hx
  have f4 := m.four
  have f5 := m.five
  have f6 := m.six
  have f7 := m.seven
  have f8 := m.eight
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [List.reverse_cons,pkSnoc,m.row]
  · rw [pkCons,m.back,Nat.add_comm]
  · rw [List.reverse_cons]
    split
    · rename_i z
      rw [z,headerEight _ _ (by rw [List.length_reverse];omega),m.head,m.place,List.length_reverse]
    · rw [headerSnoc _ _ _ (by omega) (by rw [List.length_reverse];omega),m.head,m.place,List.length_reverse]
  · rw [m.place,List.length_cons]
  · rw [List.length_cons];omega
  · exact fun y u => m.good y (List.mem_cons_of_mem _ u)
  all_goals
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp at f4 f5 f6 f7 f8 ⊢ <;> omega

theorem arm_zero {c : Bool} {g : Nat → Nat} (z : g 0 = 0) : arm c g 0 = 0 := by cases c <;> [rfl;exact z]
theorem arm_back {c : Bool} {g : Nat → Nat} (z : g 0 = 0) (h : arm c g s ≠ 0) : s ≠ 0 := by
  rintro rfl
  exact h (arm_zero z)
theorem arm_at {c : Bool} {g : Nat → Nat} (h : arm c g s ≠ 0) (y : c=true) : g s ≠ 0 := by
  subst y
  exact h

theorem five_zero {go : Nat → Step} (zero : ∀ x a b c d e p r h j, go x a b c d e p r h j 0 = 0) :
    five lo go a b c d e p r h j 0 = 0 := by
  unfold five arm4 arm5 arm6 arm7 arm8
  simp only [ties]
  rw [arm_zero (zero ..),arm_zero (zero ..),arm_zero (zero ..),arm_zero (zero ..),arm_zero (zero ..)]

theorem walk_zero {leaf : Nat → Nat → Nat → Nat → Nat} (zero : ∀ p r h, leaf p r h 0 = 0) (k : Nat)
    {a b c d e p r h j : Nat} : walk leaf lo k a b c d e p r h j 0 = 0 := by
  induction k generalizing a b c d e p r h j with
  | zero => exact zero _ _ _
  | succ k ih => exact five_zero (go:=fun _ => walk leaf lo k) fun _ _ _ _ _ _ _ _ _ _ => ih

theorem five_spec {go : Nat → Step} {x : Nat}
    (zero : ∀ x a b c d e p r h j, go x a b c d e p r h j 0 = 0)
    (m : Mid n q (x::w) a b c d e p r h j) (low : lo≤x)
    (ok : five lo go a b c d e p r h j s ≠ 0) :
    ∃ a b c d e p r h j s, Mid n (x::q) w a b c d e p r h j ∧ go x a b c d e p r h j s ≠ 0 := by
  have g := m.grow
  have hx := m.good x (List.mem_cons_self ..)
  have f4 := m.four
  have f5 := m.five
  have f6 := m.six
  have f7 := m.seven
  have f8 := m.eight
  have pl := m.place
  subst pl
  unfold five arm4 arm5 arm6 arm7 arm8 at ok
  simp only [ties,unit] at ok
  have t8 := arm_at ok
  have o7 := arm_back (zero ..) ok
  have t7 := arm_at o7
  have o6 := arm_back (zero ..) o7
  have t6 := arm_at o6
  have o5 := arm_back (zero ..) o6
  have t5 := arm_at o5
  have o4 := arm_back (zero ..) o5
  have t4 := arm_at o4
  clear ok o7 o6 o5 o4
  simp only [Prefix.allowed,List.mem_cons,List.not_mem_nil,or_false] at hx
  have k4 (k : Nat) : Nat.add 1120 k = Nat.add (32*(4+31)) k := rfl
  have k5 (k : Nat) : Nat.add 32 (Nat.add 1120 k) = Nat.add (32*(5+31)) k := by change 32+(1120+k)=1152+k;omega
  have k6 (k : Nat) : Nat.add 64 (Nat.add 1120 k) = Nat.add (32*(6+31)) k := by change 64+(1120+k)=1184+k;omega
  have k7 (k : Nat) : Nat.add 96 (Nat.add 1120 k) = Nat.add (32*(7+31)) k := by change 96+(1120+k)=1216+k;omega
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · refine ⟨_,_,_,_,_,_,_,_,_,_,?_,t4 (by rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq];simp at f4;omega)⟩
    convert g using 1
    all_goals first
      | rfl
      | exact (if_pos rfl).symm
      | exact (if_neg (by decide)).symm
      | (rw [if_neg (by decide)];first | rw [k5] | rw [k6] | rw [k7] | rw [k4])
      | (rw [show 4-4=0 from rfl,Nat.zero_mul];rfl)
      | (rw [show 5-4=1 from rfl,Nat.one_mul];rfl)
  · refine ⟨_,_,_,_,_,_,_,_,_,_,?_,t5 (by rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq];simp at f5;omega)⟩
    convert g using 1
    all_goals first
      | rfl
      | exact (if_pos rfl).symm
      | exact (if_neg (by decide)).symm
      | (rw [if_neg (by decide)];first | rw [k5] | rw [k6] | rw [k7] | rw [k4])
      | (rw [show 4-4=0 from rfl,Nat.zero_mul];rfl)
      | (rw [show 5-4=1 from rfl,Nat.one_mul];rfl)
  · refine ⟨_,_,_,_,_,_,_,_,_,_,?_,t6 (by rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq];simp at f6;omega)⟩
    convert g using 1
    all_goals first
      | rfl
      | exact (if_pos rfl).symm
      | exact (if_neg (by decide)).symm
      | (rw [if_neg (by decide)];first | rw [k5] | rw [k6] | rw [k7] | rw [k4])
      | (rw [show 4-4=0 from rfl,Nat.zero_mul];rfl)
      | (rw [show 5-4=1 from rfl,Nat.one_mul];rfl)
  · refine ⟨_,_,_,_,_,_,_,_,_,_,?_,t7 (by rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq];simp at f7;omega)⟩
    convert g using 1
    all_goals first
      | rfl
      | exact (if_pos rfl).symm
      | exact (if_neg (by decide)).symm
      | (rw [if_neg (by decide)];first | rw [k5] | rw [k6] | rw [k7] | rw [k4])
      | (rw [show 4-4=0 from rfl,Nat.zero_mul];rfl)
      | (rw [show 5-4=1 from rfl,Nat.one_mul];rfl)
  · refine ⟨_,_,_,_,_,_,_,_,_,_,?_,t8 (by rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq];simp at f8;omega)⟩
    convert g using 1
    all_goals first
      | rfl
      | exact (if_pos rfl).symm
      | exact (if_neg (by decide)).symm
      | (rw [if_neg (by decide)];first | rw [k5] | rw [k6] | rw [k7] | rw [k4])
      | (rw [show 4-4=0 from rfl,Nat.zero_mul];rfl)
      | (rw [show 5-4=1 from rfl,Nat.one_mul];rfl)

theorem walk_spec {leaf : Nat → Nat → Nat → Nat → Nat} (zero : ∀ p r h, leaf p r h 0 = 0)
    (m : Mid n q w a b c d e p r h j) (low : ∀ x∈w, lo≤x)
    (ok : walk leaf lo w.length a b c d e p r h j s ≠ 0) :
    ∃ s, leaf (pk (q.reverse++w)) (pk (w.reverse++q)) (header n (q.reverse++w)) s ≠ 0 := by
  induction w generalizing q a b c d e p r h j s with
  | nil =>
    refine ⟨s,?_⟩
    rw [List.append_nil,List.reverse_nil,List.nil_append,←m.row,←m.back,←m.head]
    exact ok
  | cons x w ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,m',ok'⟩ := five_spec (go:=fun _ => walk leaf lo w.length)
      (fun _ _ _ _ _ _ _ _ _ _ => walk_zero zero _) m (low x (List.mem_cons_self ..)) ok
    have t := ih m' (fun y u => low y (List.mem_cons_of_mem _ u)) ok'
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using t

/-- The whole run: the first letter is the least of the row. -/
noncomputable def run (leaf : Nat → Nat → Nat → Nat → Nat) (n : Nat) (t : Tables30) : Nat :=
  tie (header n []) fun h =>
  five 4 (fun x => walk leaf x (Nat.sub n 1)) (classCount (Prefix.push t n) 4) (classCount (Prefix.push t n) 5)
    (classCount (Prefix.push t n) 6) (classCount (Prefix.push t n) 7) (classCount (Prefix.push t n) 8) 0 0 h 1 1

theorem run_spec {leaf : Nat → Nat → Nat → Nat → Nat} {t : Tables30} (zero : ∀ p r h, leaf p r h 0 = 0)
    (ok : run leaf n t ≠ 0) (pos : 0<n) (small : n<31) (len : w.length=n) (good : ∀ x∈w, x∈Prefix.allowed)
    (fit : fits t n w=true) (can : unique w=true) : ∃ s, leaf (pk w) (pk w.reverse) (header n w) s ≠ 0 := by
  have size : Prefix.size t (n::w) := fun i hi => of_decide_eq_true (List.all_eq_true.mp fit i hi)
  have z := Prefix.quota _ _ _ size
  cases w with
  | nil => simp at len;omega
  | cons x w =>
    have m : Mid n [] (x::w) (classCount (Prefix.push t n) 4) (classCount (Prefix.push t n) 5)
        (classCount (Prefix.push t n) 6) (classCount (Prefix.push t n) 7) (classCount (Prefix.push t n) 8) 0 0
        (header n []) 1 :=
      ⟨rfl,rfl,rfl,rfl,by rw [len];simpa using small,good,z 4 (by decide),z 5 (by decide),z 6 (by decide),z 7 (by decide),z 8 (by decide)⟩
    unfold run at ok
    rw [ties] at ok
    have four : 4≤x := by
      have := good x (List.mem_cons_self ..)
      simp [Prefix.allowed] at this
      omega
    obtain ⟨_,_,_,_,_,_,_,_,_,_,m',ok'⟩ := five_spec (fun _ _ _ _ _ _ _ _ _ _ => walk_zero zero _) m four ok
    have l : Nat.sub n 1 = w.length := by
      change n-1 = _
      rw [←len,List.length_cons,Nat.add_sub_cancel]
    rw [l] at ok'
    have least := Prefix.smallest x w good can
    have t := walk_spec zero m' (fun y u => least y (List.mem_cons_of_mem _ u)) ok'
    simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] using t

/-! ## The blocks of a class -/

inductive Bin where
  | leaf (r root : Nat)
  | node (k : Nat) (a b : Bin)

noncomputable def Bin.at (b : Bin) (f : Nat) (g : Nat → Nat → Bool) : Bool :=
  Bin.rec (motive:=fun _ => Bool) (fun r x => g r x) (fun k _ _ x y => bif Nat.blt f k then x else y) b

/-- What a block with `r` places and header `x` gives: with `r=0` a block with one header, else a pool. -/
def Cell (t : Tables30) (Ω : Family) (r x : Nat) : Prop :=
  if r=0 then Refuted t Ω x else ∀ i, i<r → Refuted t Ω (pick r x i)

noncomputable def Bin.Good (t : Tables30) (Ω : Family) (b : Bin) : Prop :=
  Bin.rec (motive:=fun _ => Prop) (fun r x => Cell t Ω r x) (fun _ _ _ x y => x ∧ y) b

variable {t : Tables30} {Ω : Family}

theorem Bin.good_at {b : Bin} (h : b.Good t Ω) {f : Nat} {g : Nat → Nat → Bool} (ok : b.at f g=true) :
    ∃ r x, Cell t Ω r x ∧ g r x=true := by
  induction b with
  | leaf r x => exact ⟨r,x,h,ok⟩
  | node k a b iha ihb =>
    change (bif Nat.blt f k then a.at f g else b.at f g)=true at ok
    cases z : Nat.blt f k <;> rw [z] at ok
    · exact ihb h.2 ok
    · exact iha h.1 ok

theorem solo {x : Nat} (h : Refuted t Ω x) : (Bin.leaf 0 x).Good t Ω := h
theorem pool {r x : Nat} (pos : r≠0) (h : ∀ i, i<r → Refuted t Ω (pick r x i)) : (Bin.leaf r x).Good t Ω := by
  change Cell t Ω r x
  rw [Cell,if_neg pos]
  exact h
theorem both {k : Nat} {a b : Bin} (h : a.Good t Ω) (g : b.Good t Ω) : (Bin.node k a b).Good t Ω := ⟨h,g⟩

/-- Entry `v` of the list names place `v mod 1024` in block `v / 1024`. -/
noncomputable def hit (b : Bin) (v h : Nat) : Bool :=
  b.at (Nat.div v 1024) fun r x => bif Nat.beq r 0 then Nat.beq x h else
    Nat.blt (Nat.mod v 1024) r && Nat.beq (pick r x (Nat.mod v 1024)) h

theorem hitOK {b : Bin} (good : b.Good t Ω) {v h : Nat} (ok : hit b v h=true) : Refuted t Ω h := by
  obtain ⟨r,x,z,o⟩ := Bin.good_at good ok
  unfold Cell at z
  split at z
  · rename_i e
    subst e
    exact Nat.eq_of_beq_eq_true o ▸ z
  · rename_i e
    have u : Nat.beq r 0=false := by cases r <;> [exact absurd rfl e;rfl]
    rw [u,cond_false,Bool.and_eq_true,Nat.blt_eq] at o
    exact Nat.eq_of_beq_eq_true o.2 ▸ z _ o.1

noncomputable def leaf (n m1 m E : Nat) (b : Bin) (p r h s : Nat) : Nat :=
  bif Nat.beq s 0 then 0 else
  bif turns n m1 m p p && turns n m1 m p r then
    tie (Nat.land (Nat.shiftRight E (Nat.mul 24 s)) 16777215) fun v => bif hit b v h then Nat.add s 1 else 0
  else s

/-- The result of a class from one run. -/
theorem rows {n E : Nat} {codes : List Nat} {c : Offer → Prop} {b : Bin} (hn : n=4 ∨ n=5 ∨ n=7 ∨ n=8)
    (roster : T30.Exit6.Roster codes)
    (ok : run (leaf n (8^n+1) (8^n) E b) n t ≠ 0)
    (good : ∀ {Ω : Family}, Context t Ω codes → (fair c).book (P16 t Ω) → b.Good t Ω) :
    Result t n codes (fair c) := by
  intro Ω atlas turns stars faces p paid w T v root valid
  apply Classical.byContradiction
  intro no
  obtain ⟨len,bd,fit,small,h,hv,e,c',d,u,cyc,key⟩ := root
  have ctx : Context t Ω codes := ⟨atlas,turns,roster,no⟩
  obtain ⟨s,z⟩ := run_spec (fun _ _ _ => rfl) ok (by omega) (by omega) len bd fit small
  obtain ⟨t1,t2⟩ := turnsLeast hn len bd small
  have a : hit b (Nat.land (Nat.shiftRight E (Nat.mul 24 s)) 16777215) (header n w)=true := by
    unfold leaf at z
    rw [t1,t2,ties] at z
    cases y : Nat.beq s 0
    · rw [y] at z
      simp only [Bool.and_self,cond_true,cond_false] at z
      cases o : hit b (Nat.land (Nat.shiftRight E (Nat.mul 24 s)) 16777215) (header n w)
      · rw [o] at z;exact absurd rfl z
      · rfl
    · rw [y] at z;exact absurd rfl z
  exact hitOK (good ctx faces) a ⟨T,v,h,hv,e,c'⟩
end
end T30.Twin.Search.Packed.Pilot.Batch
end
