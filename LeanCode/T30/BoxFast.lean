module
public import T30.BoxList

/-!
# Fast check of a cover with many boxes

`Cert.Net.down` checks in every leaf of a tree of cuts that the labels of the cell and of the box agree, and in every
cut all edges. `downF` does this once for all leaves with the same labels: a leaf compares the limits of the edges
only, a cut compares one number with two limits. `coverFast` gives the statement `Covers` that the boxes need.
-/

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace Cert.Net

theorem at40_eq (v j : ℕ) : at40 v j = v / 2^(40*j) % 2^40 := by
  change Nat.land (Nat.shiftRight v (40*j)) (Nat.pred (Nat.shiftLeft 1 40)) = _
  have e : Nat.pred (Nat.shiftLeft 1 40) = 2^40-1 := by decide
  rw [e]
  change (v >>> (40*j)) &&& (2^40-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]

/-- The fields of a number that is given by the fields below `m`, the field `m` and the fields above. -/
theorem fields (m j A C u : ℕ) (hA : A < 2^(40*m)) (hu : u < 2^40) :
    at40 (A+2^(40*m)*(u+2^40*C)) j = if j=m then u else if j<m then at40 A j else at40 C (j-m-1) := by
  have pos (k : ℕ) : 0 < 2^k := Nat.two_pow_pos k
  rw [at40_eq,at40_eq,at40_eq]
  rcases Nat.lt_trichotomy j m with h | h | h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_lt h
    have e : 2^(40*(j+r+1)) = 2^(40*j)*(2^40*2^(40*r)) := by rw [← Nat.pow_add,← Nat.pow_add]; congr 1; ring
    rw [if_neg (by omega),if_pos h,e,Nat.mul_assoc,Nat.add_mul_div_left _ _ (pos _),Nat.mul_assoc,
      Nat.add_mul_mod_self_left]
  · subst h
    rw [if_pos rfl,Nat.add_mul_div_left _ _ (pos _),Nat.div_eq_of_lt hA,Nat.zero_add,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hu]
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_lt h
    have e : 2^(40*(m+r+1)) = 2^(40*m)*(2^40*2^(40*r)) := by rw [← Nat.pow_add,← Nat.pow_add]; congr 1; ring
    rw [if_neg (by omega),if_neg (by omega),e,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (pos _),
      Nat.div_eq_of_lt hA,Nat.zero_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (pos _),
      Nat.div_eq_of_lt hu,Nat.zero_add,show m+r+1-m-1=r by omega]

theorem split (b m : ℕ) : b = b%2^(40*m)+2^(40*m)*(at40 b m+2^40*(b/2^(40*m)/2^40)) := by
  rw [at40_eq,Nat.mod_add_div,Nat.mod_add_div]

theorem at40_lt (b m : ℕ) : at40 b m < 2^40 := by rw [at40_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Replace one field. -/
theorem replace (b m t j : ℕ) (ht : t < 2^40) :
    at40 (b%2^(40*m)+2^(40*m)*(t+2^40*(b/2^(40*m)/2^40))) j = if j=m then t else at40 b j := by
  have hA : b%2^(40*m) < 2^(40*m) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [fields m j _ _ t hA ht]
  by_cases h : j=m
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]
    conv_rhs => rw [split b m]
    rw [fields m j _ _ _ hA (at40_lt b m),if_neg h]

theorem field_left {b m t : ℕ} (le : t ≤ at40 b m) (j : ℕ) :
    at40 (b-Nat.shiftLeft (at40 b m-t) (40*m)) j = if j=m then t else at40 b j := by
  have ht := lt_of_le_of_lt le (at40_lt b m)
  rw [← replace b m t j ht]
  congr 1
  have s : Nat.shiftLeft (at40 b m-t) (40*m) = 2^(40*m)*(at40 b m-t) := by
    change (at40 b m-t) <<< (40*m) = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm]
  rw [s]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
  have q := split b m
  generalize b%2^(40*m) = A at q ⊢
  generalize b/2^(40*m)/2^40 = C at q ⊢
  generalize 2^(40*m) = K at q ⊢
  rw [hd] at q ⊢
  rw [Nat.add_sub_cancel_left,q]
  have r : A+K*(t+d+2^40*C) = A+K*(t+2^40*C)+K*d := by ring
  rw [r,Nat.add_sub_cancel]

theorem field_right {b m t : ℕ} (ge : at40 b m ≤ t) (ht : t < 2^40) (j : ℕ) :
    at40 (b+Nat.shiftLeft (t-at40 b m) (40*m)) j = if j=m then t else at40 b j := by
  rw [← replace b m t j ht]
  congr 1
  have s : Nat.shiftLeft (t-at40 b m) (40*m) = 2^(40*m)*(t-at40 b m) := by
    change (t-at40 b m) <<< (40*m) = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm]
  rw [s]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ge
  have q := split b m
  generalize b%2^(40*m) = A at q ⊢
  generalize b/2^(40*m)/2^40 = C at q ⊢
  generalize 2^(40*m) = K at q ⊢
  generalize at40 b m = f at q hd ⊢
  subst hd
  rw [Nat.add_sub_cancel_left,q]
  ring

/-- A cut between the two limits of an edge gives the two halves of the cell. -/
theorem cuts_ok {b i t : ℕ} (l : at40 b (2*i) ≤ t) (h : t ≤ at40 b (2*i+1)) :
    cuts b i t (leftBox b i t) (rightBox b i t) = true := by
  have ht := lt_of_le_of_lt h (at40_lt b _)
  have x (j : ℕ) : at40 (leftBox b i t) j = if j=2*i+1 then t else at40 b j := by
    have e : 80*i+40 = 40*(2*i+1) := by ring
    unfold leftBox
    rw [e]
    exact field_left h j
  have y (j : ℕ) : at40 (rightBox b i t) j = if j=2*i then t else at40 b j := by
    have e : 80*i = 40*(2*i) := by ring
    unfold rightBox
    rw [e]
    exact field_right l ht j
  unfold cuts test
  rw [List.all_eq_true]
  intro j _
  unfold lo hi
  rw [x,x,y,y,if_neg (by omega),if_neg (by omega)]
  by_cases k : j.val=i
  · simp [k]
  · simp [k]

/-- One bit above each of the first `n` fields. -/
def guards : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^39+2^40*guards n
/-- `guards` for the limits of all edges, and its halves for the lower and the upper limits. -/
def G : ℕ := Nat.mul (2^39) (Nat.div (Nat.pred (Nat.shiftLeft 1 (Nat.mul 80 84))) (Nat.pred (Nat.shiftLeft 1 40)))
def Gl : ℕ := Nat.mul (2^39) (Nat.div (Nat.pred (Nat.shiftLeft 1 (Nat.mul 80 84))) (Nat.pred (Nat.shiftLeft 1 80)))
def Gu : ℕ := Nat.mul (2^79) (Nat.div (Nat.pred (Nat.shiftLeft 1 (Nat.mul 80 84))) (Nat.pred (Nat.shiftLeft 1 80)))
theorem G_eq : G = guards (2*84) := by decide +kernel
theorem G_bit : ∀ k < 2*84, G.testBit (40*k+39) = true := by decide +kernel
theorem Gl_bit : ∀ k < 84, Gl.testBit (40*(2*k)+39) = true := by decide +kernel
theorem Gu_bit : ∀ k < 84, Gu.testBit (40*(2*k+1)+39) = true := by decide +kernel

theorem at40_zero (v : ℕ) : at40 v 0 = v%2^40 := by rw [at40_eq]; simp
theorem at40_succ (v k : ℕ) : at40 v (k+1) = at40 (v/2^40) k := by
  rw [at40_eq,at40_eq,show 40*(k+1)=40+40*k by ring,Nat.pow_add,← Nat.div_div_eq_div_mul]

theorem below_guards : ∀ (n b : ℕ), b < 2^(40*n) → (∀ k, at40 b k < 2^39) → b ≤ guards n
  | 0,b,h,_ => by simp at h; simp [h]
  | n+1,b,h,s => by
    have s0 := s 0
    rw [at40_zero] at s0
    have q : b/2^40 < 2^(40*n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add]
      exact h.trans_eq (by congr 1)
    have r := below_guards n (b/2^40) q fun k => by rw [← at40_succ]; exact s (k+1)
    have e := Nat.mod_add_div b (2^40)
    change b ≤ 2^39+2^40*guards n
    omega

/-- The differences of all fields at once. -/
theorem at40_diff : ∀ (n a b : ℕ), b < 2^(40*n) → (∀ k, at40 a k < 2^39) → (∀ k, at40 b k < 2^39) →
    ∀ k < n, at40 (a+guards n-b) k = at40 a k+2^39-at40 b k
  | 0,_,_,_,_,_ => fun k h => absurd h (by omega)
  | n+1,a,b,h,sa,sb => by
    have a0 := sa 0
    have b0 := sb 0
    rw [at40_zero] at a0 b0
    have q : b/2^40 < 2^(40*n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add]
      exact h.trans_eq (by congr 1)
    have sb' : ∀ k, at40 (b/2^40) k < 2^39 := fun k => by rw [← at40_succ]; exact sb (k+1)
    have sa' : ∀ k, at40 (a/2^40) k < 2^39 := fun k => by rw [← at40_succ]; exact sa (k+1)
    have r := below_guards n (b/2^40) q sb'
    have ea := Nat.mod_add_div a (2^40)
    have eb := Nat.mod_add_div b (2^40)
    have e : a+guards (n+1)-b = (a%2^40+2^39-b%2^40)+2^40*(a/2^40+guards n-b/2^40) := by
      change a+(2^39+2^40*guards n)-b = _
      omega
    have c : a%2^40+2^39-b%2^40 < 2^40 := by omega
    intro k hk
    cases k with
    | zero =>
      rw [at40_zero,at40_zero,at40_zero,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c]
    | succ k =>
      rw [at40_succ,at40_succ,at40_succ,e,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt c,
        Nat.zero_add]
      exact at40_diff n _ _ q sa' sb' k (by omega)

theorem at40_bit (v k : ℕ) : (at40 v k).testBit 39 = v.testBit (40*k+39) := by
  rw [at40_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp [Nat.add_comm]

theorem small {v : ℕ} (h : v < 2^(40*(2*84))) (z : Nat.land v G = 0) (k : ℕ) : at40 v k < 2^39 := by
  by_cases lt : k < 2*84
  · refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · rw [at40_bit]
      have q := congrArg (fun w => Nat.testBit w (40*k+39)) z
      change (v &&& G).testBit (40*k+39) = Nat.testBit 0 (40*k+39) at q
      rw [Nat.testBit_and,G_bit k lt,Bool.and_true,Nat.zero_testBit] at q
      exact q
    · exact Nat.testBit_lt_two_pow ((at40_lt v k).trans_le (Nat.pow_le_pow_right (by decide) hi))
  · have big : v < 2^(40*k) := h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [at40_eq,Nat.div_eq_of_lt big]
    decide

/-- Every edge of the cell `a` has its limits between those of the box `b`. -/
noncomputable def within (a b : ℕ) : Bool :=
  bif Nat.beq (Nat.shiftRight (Nat.lor a b) (Nat.mul 80 84)) 0 then
    bif Nat.beq (Nat.land (Nat.lor a b) G) 0 then
      bif Nat.beq (Nat.land (Nat.sub (Nat.add a G) b) Gl) Gl then
        Nat.beq (Nat.land (Nat.sub (Nat.add b G) a) Gu) Gu
      else false
    else false
  else false

theorem bif_true {a b : Bool} (h : (bif a then b else false) = true) : a = true ∧ b = true := by
  cases a
  · exact absurd h (by simp)
  · exact ⟨rfl,h⟩

theorem order {a b g k : ℕ} (hb : b < 2^(40*(2*84))) (sa : ∀ k, at40 a k < 2^39) (sb : ∀ k, at40 b k < 2^39)
    (h : Nat.land (Nat.sub (Nat.add a G) b) g = g) (bit : g.testBit (40*k+39) = true) (lt : k < 2*84) :
    at40 b k ≤ at40 a k := by
  have q := congrArg (fun w => Nat.testBit w (40*k+39)) h
  change ((a+G-b) &&& g).testBit (40*k+39) = Nat.testBit g (40*k+39) at q
  rw [Nat.testBit_and,bit,Bool.and_true,← at40_bit,G_eq,at40_diff _ a b hb sa sb k lt] at q
  have r := Nat.ge_two_pow_of_testBit q
  have := sa k
  omega

theorem within_ok {a b : ℕ} (h : within a b = true) : ∀ k < 84,
    at40 b (2*k) ≤ at40 a (2*k) ∧ at40 a (2*k+1) ≤ at40 b (2*k+1) := by
  obtain ⟨h1,h⟩ := bif_true h
  obtain ⟨h2,h⟩ := bif_true h
  obtain ⟨h3,h4⟩ := bif_true h
  have e1 := Nat.eq_of_beq_eq_true h1
  have e2 := Nat.eq_of_beq_eq_true h2
  have e3 := Nat.eq_of_beq_eq_true h3
  have e4 := Nat.eq_of_beq_eq_true h4
  change (a ||| b) >>> (80*84) = 0 at e1
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff] at e1
  have lt : (a ||| b) < 2^(40*(2*84)) := e1.resolve_left (Nat.two_pow_pos _).ne'
  have la : a < 2^(40*(2*84)) := Nat.left_le_or.trans_lt lt
  have lb : b < 2^(40*(2*84)) := Nat.right_le_or.trans_lt lt
  change (a ||| b) &&& G = 0 at e2
  rw [Nat.and_or_distrib_right] at e2
  have za : Nat.land a G = 0 := Nat.eq_zero_of_le_zero (e2 ▸ Nat.left_le_or)
  have zb : Nat.land b G = 0 := Nat.eq_zero_of_le_zero (e2 ▸ Nat.right_le_or)
  have sa := small la za
  have sb := small lb zb
  intro k hk
  exact ⟨order lb sa sb e3 (Gl_bit k hk) (by omega),order la sb sa e4 (Gu_bit k hk) (by omega)⟩

/-- The labels of a cell and of a box agree; the edges have the same numbers. -/
noncomputable def frame (h : Inv) (e e' p m : Nat) : Bool :=
  test (fun i => readV (h p m).1 (readV p i) == i) &&
  test (fun i =>
    (readE m i == i) && (readE (h p m).2 i == i) && same e e' (readV p) i i 0 && same e e' (readV p) i i 2)

theorem link_ok {h : Inv} {e p m b : Nat} {s : Stamp} (f : frame h e s.e p m = true)
    (w : within b s.b = true) : link h ⟨e,b⟩ s p m = true := by
  unfold frame at f
  rw [Bool.and_eq_true] at f
  unfold link
  rw [Bool.and_eq_true]
  refine ⟨f.1,?_⟩
  have g := f.2
  unfold test at g ⊢
  rw [List.all_eq_true] at g ⊢
  intro i hi
  have q := g i hi
  simp only [Bool.and_eq_true,beq_iff_eq] at q
  obtain ⟨⟨⟨q1,q2⟩,q3⟩,q4⟩ := q
  have z := within_ok w i.val i.isLt
  simp only [q1,q2,q3,q4,beq_self_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.true_and,true_and]
  exact ⟨z.1,z.2⟩

noncomputable def downF (h : Inv) (lib : List Stamp) (e e' p' m' : Nat) (t : Cut) : Nat → Bool :=
  Cut.rec (motive := fun _ => Nat → Bool)
    (fun i p m b => match lib[i]? with
      | none => false
      | some s => bif and (Nat.beq p p') (and (Nat.beq m m') (Nat.beq s.e e')) then within b s.b
          else link h ⟨e,b⟩ s p m)
    (fun i t _ _ l u b =>
      bif and (Nat.ble (at40 b (Nat.mul 2 i)) t) (Nat.ble t (at40 b (Nat.succ (Nat.mul 2 i)))) then
        and (bindN (leftBox b i t) l) (bindN (rightBox b i t) u)
      else false) t

theorem bindN_eq (e : Nat) (k : Nat → Bool) : bindN e k = k e := rfl

theorem downF_ok {h : Inv} {lib : List Stamp} {e e' p' m' : Nat} (f : frame h e e' p' m' = true) :
    ∀ (t : Cut) (b : Nat), downF h lib e e' p' m' t b = true → down h lib e t b = true := by
  intro t
  induction t with
  | leaf i p m =>
    intro b d
    change (match lib[i]? with
      | none => false
      | some s => bif and (Nat.beq p p') (and (Nat.beq m m') (Nat.beq s.e e')) then within b s.b
          else link h ⟨e,b⟩ s p m) = true at d
    unfold down
    cases q : lib[i]? with
    | none => rw [q] at d; exact absurd d (by simp)
    | some s =>
      rw [q] at d
      change (bif and (Nat.beq p p') (and (Nat.beq m m') (Nat.beq s.e e')) then within b s.b
          else link h ⟨e,b⟩ s p m) = true at d
      change link h ⟨e,b⟩ s p m = true
      cases c : and (Nat.beq p p') (and (Nat.beq m m') (Nat.beq s.e e')) with
      | false => rw [c] at d; exact d
      | true =>
        rw [c] at d
        simp only [Bool.and_eq_true] at c
        have c1 := Nat.eq_of_beq_eq_true c.1
        have c2 := Nat.eq_of_beq_eq_true c.2.1
        have c3 := Nat.eq_of_beq_eq_true c.2.2
        subst c1 c2 c3
        exact link_ok f d
  | fork i t l u il iu =>
    intro b d
    change (bif and (Nat.ble (at40 b (Nat.mul 2 i)) t) (Nat.ble t (at40 b (Nat.succ (Nat.mul 2 i)))) then
        and (downF h lib e e' p' m' l (leftBox b i t)) (downF h lib e e' p' m' u (rightBox b i t))
      else false) = true at d
    cases c : and (Nat.ble (at40 b (Nat.mul 2 i)) t) (Nat.ble t (at40 b (Nat.succ (Nat.mul 2 i)))) with
    | false => rw [c] at d; exact absurd d (by simp)
    | true =>
      rw [c] at d
      change and (downF h lib e e' p' m' l (leftBox b i t)) (downF h lib e e' p' m' u (rightBox b i t)) = true at d
      simp only [Bool.and_eq_true] at c d
      unfold down
      rw [bindN_eq,bindN_eq]
      simp only [Bool.and_eq_true]
      exact ⟨⟨cuts_ok (Nat.le_of_ble_eq_true c.1) (Nat.le_of_ble_eq_true c.2),il _ d.1⟩,iu _ d.2⟩
end Cert.Net

namespace T30.Assembly.Production
open Cert.Net

theorem coverFast {c : ℕ} {t : ProofTree} {cut : Cert.Cut} (e' p m : ℕ) (one : t.branches = [(t.root,cut)])
    (fit : One.labelsFit c t.e t.root = true) (f : frame t.inv t.e e' p m = true)
    (d : downF t.inv t.lib t.e e' p m cut t.root = true) : Covers c t := by
  refine ⟨fit,?_⟩
  rw [one]
  unfold proveAll
  rw [downF_ok f cut _ d]
  unfold proveAll
  simp
end T30.Assembly.Production
