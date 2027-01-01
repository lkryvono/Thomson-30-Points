module
public import T30.BoxFast

/-!
# Covers that use images of boxes

A triangulation with an automorphism has every configuration in two labellings, so a cell may lie in the image of a
box. `Cert.Net.link` allows this for every leaf, but it compares all labels again. `downG` compares the labels once for
every automorphism of a list (`image`); a leaf then moves the limits of the cell to the edges of the box (`moved`) and
compares numbers only. `coverImages` gives the statement `Covers` that the boxes need.
-/

@[expose] public section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace Cert.Net

/-- The edge of the box for the edge `i` of the cell. -/
noncomputable def pos (m i : ℕ) : ℕ := Nat.mod (atN m 8 i) 84

theorem pos_eq (m : ℕ) (i : E) : (readE m i).val = pos m i.val := rfl

/-- The limits of the edges below `k`, those of the edge `i` at the place `pos m i`. -/
noncomputable def moved (b m k : ℕ) : ℕ :=
  Nat.rec 0 (fun i r => Nat.lor r (Nat.shiftLeft (Nat.land (Nat.shiftRight b (Nat.mul 80 i))
    (Nat.pred (Nat.shiftLeft 1 80))) (Nat.mul 80 (pos m i)))) k

theorem moved_succ (b m k : ℕ) :
    moved b m (k+1) = moved b m k ||| (((b >>> (80*k)) &&& (2^80-1)) <<< (80*pos m k)) := by
  have e : Nat.pred (Nat.shiftLeft 1 80) = 2^80-1 := by decide
  rw [← e]
  rfl

theorem moved_bit (b m : ℕ) : ∀ k t, (moved b m k).testBit t = true ↔
    ∃ i < k, 80*pos m i ≤ t ∧ t < 80*pos m i+80 ∧ b.testBit (80*i+(t-80*pos m i)) = true
  | 0,t => by
    change (0:ℕ).testBit t = true ↔ _
    simp
  | k+1,t => by
    rw [moved_succ,Nat.testBit_or,Bool.or_eq_true,moved_bit b m k t,Nat.testBit_shiftLeft,Nat.testBit_and,
      Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (⟨i,hi,h⟩ | ⟨h1,h2,h3⟩)
      · exact ⟨i,by omega,h⟩
      · exact ⟨k,by omega,h1,by omega,h2⟩
    · rintro ⟨i,hi,h1,h2,h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact .inl ⟨i,hi,h1,h2,h3⟩
      · exact .inr ⟨h1,h3,by omega⟩

theorem at40_test (v k s : ℕ) : (at40 v k).testBit s = (decide (s < 40) && v.testBit (40*k+s)) := by
  rw [at40_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.add_comm]

theorem moved_field {b m : ℕ} (inj : ∀ i < 84, ∀ j < 84, pos m i = pos m j → i = j) {i : ℕ} (hi : i < 84) {d : ℕ}
    (hd : d < 2) : at40 (moved b m 84) (2*pos m i+d) = at40 b (2*i+d) := by
  refine Nat.eq_of_testBit_eq fun s => ?_
  rw [at40_test,at40_test]
  by_cases hs : s < 40
  · simp only [hs,decide_true,Bool.true_and]
    rw [Bool.eq_iff_iff,moved_bit]
    constructor
    · rintro ⟨j,hj,h1,h2,h3⟩
      have : pos m i = pos m j := by omega
      obtain rfl := inj i hi j hj this
      convert h3 using 2
      omega
    · intro h
      refine ⟨i,hi,by omega,by omega,?_⟩
      convert h using 2
      omega
  · simp [hs]

/-- The labels of a cell and of the image of a box agree. -/
noncomputable def image (h : Inv) (e e' p m : ℕ) : Bool :=
  test (fun i => readV (h p m).1 (readV p i) == i) &&
  test (fun i =>
    (readE (h p m).2 (readE m i) == i) && same e e' (readV p) i (readE m i) 0 && same e e' (readV p) i (readE m i) 2)

theorem link_image {h : Inv} {e p m b : ℕ} {s : Stamp} (f : image h e s.e p m = true)
    (w : within (moved b m 84) s.b = true) : link h ⟨e,b⟩ s p m = true := by
  unfold image at f
  rw [Bool.and_eq_true] at f
  unfold link
  rw [Bool.and_eq_true]
  refine ⟨f.1,?_⟩
  have g := f.2
  unfold test at g ⊢
  rw [List.all_eq_true] at g ⊢
  have inv : ∀ i : E, readE (h p m).2 (readE m i) = i := fun i => by
    have q := g i (List.mem_finRange i)
    simp only [Bool.and_eq_true,beq_iff_eq] at q
    exact q.1.1
  have inj : ∀ i < 84, ∀ j < 84, pos m i = pos m j → i = j := by
    intro i hi j hj q
    have r : readE m ⟨i,hi⟩ = readE m ⟨j,hj⟩ := Fin.ext q
    have := (inv ⟨i,hi⟩).symm.trans ((congrArg (readE (h p m).2) r).trans (inv ⟨j,hj⟩))
    exact congrArg Fin.val this
  intro i hi
  have q := g i hi
  simp only [Bool.and_eq_true,beq_iff_eq] at q
  obtain ⟨⟨q1,q2⟩,q3⟩ := q
  have z := within_ok w (pos m i.val) (readE m i).isLt
  have l := moved_field (b:=b) inj i.isLt (d:=0) (by decide)
  have u := moved_field (b:=b) inj i.isLt (d:=1) (by decide)
  rw [Nat.add_zero,Nat.add_zero] at l
  rw [l,u] at z
  simp only [q1,q2,q3,beq_self_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.true_and]
  exact ⟨z.1,z.2⟩

/-- `downF` with a list of automorphisms: labels of the box, vertices, edges. -/
noncomputable def downG (lib : List Stamp) (F : List (ℕ × ℕ × ℕ)) (e' p' m' : ℕ) (t : Cut) : ℕ → Bool :=
  Cut.rec (motive := fun _ => ℕ → Bool)
    (fun i p m b => match lib[i]? with
      | none => false
      | some s => bif and (Nat.beq p p') (and (Nat.beq m m') (Nat.beq s.e e')) then within b s.b
          else bif F.any (fun q => and (Nat.beq s.e q.1) (and (Nat.beq p q.2.1) (Nat.beq m q.2.2))) then
            within (moved b m 84) s.b
          else false)
    (fun i t _ _ l u b =>
      bif and (Nat.ble (at40 b (Nat.mul 2 i)) t) (Nat.ble t (at40 b (Nat.succ (Nat.mul 2 i)))) then
        and (bindN (leftBox b i t) l) (bindN (rightBox b i t) u)
      else false) t

theorem downG_ok {h : Inv} {lib : List Stamp} {F : List (ℕ × ℕ × ℕ)} {e e' p' m' : ℕ} (f : frame h e e' p' m' = true)
    (g : F.all (fun q => image h e q.1 q.2.1 q.2.2) = true) :
    ∀ (t : Cut) (b : ℕ), downG lib F e' p' m' t b = true → down h lib e t b = true := by
  intro t
  induction t with
  | leaf i p m =>
    intro b d
    change (match lib[i]? with
      | none => false
      | some s => bif and (Nat.beq p p') (and (Nat.beq m m') (Nat.beq s.e e')) then within b s.b
          else bif F.any (fun q => and (Nat.beq s.e q.1) (and (Nat.beq p q.2.1) (Nat.beq m q.2.2))) then
            within (moved b m 84) s.b
          else false) = true at d
    unfold down
    cases q : lib[i]? with
    | none => rw [q] at d; exact absurd d (by simp)
    | some s =>
      rw [q] at d
      change (bif and (Nat.beq p p') (and (Nat.beq m m') (Nat.beq s.e e')) then within b s.b
          else bif F.any (fun q => and (Nat.beq s.e q.1) (and (Nat.beq p q.2.1) (Nat.beq m q.2.2))) then
            within (moved b m 84) s.b
          else false) = true at d
      change link h ⟨e,b⟩ s p m = true
      cases c : and (Nat.beq p p') (and (Nat.beq m m') (Nat.beq s.e e')) with
      | false =>
        rw [c] at d
        obtain ⟨d1,d2⟩ := bif_true d
        obtain ⟨r,hr,c⟩ := List.any_eq_true.mp d1
        simp only [Bool.and_eq_true] at c
        have c1 := Nat.eq_of_beq_eq_true c.1
        have c2 := Nat.eq_of_beq_eq_true c.2.1
        have c3 := Nat.eq_of_beq_eq_true c.2.2
        have v := List.all_eq_true.mp g r hr
        rw [← c1,← c2,← c3] at v
        exact link_image v d2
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
        and (downG lib F e' p' m' l (leftBox b i t)) (downG lib F e' p' m' u (rightBox b i t))
      else false) = true at d
    obtain ⟨c,d⟩ := bif_true d
    simp only [Bool.and_eq_true] at c d
    unfold down
    rw [bindN_eq,bindN_eq]
    simp only [Bool.and_eq_true]
    exact ⟨⟨cuts_ok (Nat.le_of_ble_eq_true c.1) (Nat.le_of_ble_eq_true c.2),il _ d.1⟩,iu _ d.2⟩
end Cert.Net

namespace T30.Assembly.Production
open Cert.Net

theorem coverImages {c : ℕ} {t : ProofTree} {cut : Cert.Cut} (e' p m : ℕ) (F : List (ℕ × ℕ × ℕ))
    (one : t.branches = [(t.root,cut)]) (fit : One.labelsFit c t.e t.root = true) (f : frame t.inv t.e e' p m = true)
    (g : F.all (fun q => image t.inv t.e q.1 q.2.1 q.2.2) = true)
    (d : downG t.lib F e' p m cut t.root = true) : Covers c t := by
  refine ⟨fit,?_⟩
  rw [one]
  unfold proveAll
  rw [downG_ok f g cut _ d]
  unfold proveAll
  simp
end T30.Assembly.Production
