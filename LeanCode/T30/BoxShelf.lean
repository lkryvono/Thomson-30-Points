module
public import T30.BoxImage

/-!
# Covers with very many leaves

`downG` looks up the box of a leaf in a list, one entry after the other. `Shelf` keeps the same boxes in a tree with
the numbers of entries at the branches, so that a look-up takes as many steps as the tree is deep. `coverShelf` gives
the statement `Covers` that the boxes need; the boxes of the shelf from left to right have to be the list of the tree
of proofs.
-/

@[expose] public section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace Cert.Net

/-- Boxes in a tree; `n` is the number of boxes of the left part. -/
inductive Shelf where
  | one (s : Stamp)
  | two (n : ℕ) (l r : Shelf)

/-- The boxes from left to right. -/
def Shelf.list : Shelf → List Stamp
  | .one s => [s]
  | .two _ l r => l.list ++ r.list

/-- The number of boxes. -/
noncomputable def Shelf.size (t : Shelf) : ℕ :=
  Shelf.rec (motive := fun _ => ℕ) (fun _ => 1) (fun _ _ _ a b => Nat.add a b) t

/-- The numbers at the branches are right. -/
noncomputable def Shelf.sized (t : Shelf) : Bool :=
  Shelf.rec (motive := fun _ => Bool) (fun _ => true) (fun n l _ a b => and (Nat.beq n l.size) (and a b)) t

/-- The test `k` holds for the box with the number `i`. -/
noncomputable def Shelf.get (k : Stamp → Bool) (t : Shelf) : ℕ → Bool :=
  Shelf.rec (motive := fun _ => ℕ → Bool) (fun s i => bif Nat.beq i 0 then k s else false)
    (fun n _ _ a b i => bif Nat.blt i n then a i else b (Nat.sub i n)) t

theorem Shelf.size_ok : ∀ t : Shelf, t.size = t.list.length
  | .one _ => rfl
  | .two n l r => by
    change Nat.add l.size r.size = (l.list ++ r.list).length
    rw [List.length_append,← size_ok l,← size_ok r]
    rfl

theorem Shelf.get_ok {k : Stamp → Bool} : ∀ (t : Shelf) (i : ℕ), t.sized = true → t.get k i = true →
    ∃ s, t.list[i]? = some s ∧ k s = true
  | .one s, i => fun _ g => by
    change (bif Nat.beq i 0 then k s else false) = true at g
    obtain ⟨a,b⟩ := bif_true g
    have e : i = 0 := Nat.eq_of_beq_eq_true a
    subst e
    exact ⟨s,rfl,b⟩
  | .two n l r, i => fun z g => by
    change and (Nat.beq n l.size) (and l.sized r.sized) = true at z
    simp only [Bool.and_eq_true] at z
    have e : n = l.list.length := (Nat.eq_of_beq_eq_true z.1).trans (size_ok l)
    change (bif Nat.blt i n then l.get k i else r.get k (Nat.sub i n)) = true at g
    change ∃ s, (l.list ++ r.list)[i]? = some s ∧ k s = true
    cases c : Nat.blt i n with
    | true =>
      rw [c] at g
      have h : i < n := by simpa [Nat.blt_eq] using c
      rw [List.getElem?_append_left (by omega)]
      exact get_ok l i z.2.1 g
    | false =>
      rw [c] at g
      have h : ¬i < n := fun h => by
        have : Nat.blt i n = true := by simpa [Nat.blt_eq] using h
        rw [c] at this
        exact Bool.noConfusion this
      rw [List.getElem?_append_right (by omega),← e]
      exact get_ok r (i-n) z.2.2 g

theorem Shelf.join {A B : Shelf} {a b : List Stamp} (n : ℕ) (h : A.list = a) (k : B.list = b) :
    (Shelf.two n A B).list = a ++ b := by
  change A.list ++ B.list = a ++ b
  rw [h,k]

/-- `downG` with a shelf in place of the list. -/
noncomputable def downS (S : Shelf) (F : List (ℕ × ℕ × ℕ)) (e' p' m' : ℕ) (t : Cut) : ℕ → Bool :=
  Cut.rec (motive := fun _ => ℕ → Bool)
    (fun i p m b => S.get (fun s =>
      bif and (Nat.beq p p') (and (Nat.beq m m') (Nat.beq s.e e')) then within b s.b
          else bif F.any (fun q => and (Nat.beq s.e q.1) (and (Nat.beq p q.2.1) (Nat.beq m q.2.2))) then
            within (moved b m 84) s.b
          else false) i)
    (fun i t _ _ l u b =>
      bif and (Nat.ble (at40 b (Nat.mul 2 i)) t) (Nat.ble t (at40 b (Nat.succ (Nat.mul 2 i)))) then
        and (bindN (leftBox b i t) l) (bindN (rightBox b i t) u)
      else false) t

theorem downS_ok {S : Shelf} {F : List (ℕ × ℕ × ℕ)} {e' p' m' : ℕ} (z : S.sized = true) :
    ∀ (t : Cut) (b : ℕ), downS S F e' p' m' t b = true → downG S.list F e' p' m' t b = true := by
  intro t
  induction t with
  | leaf i p m =>
    intro b d
    obtain ⟨s,q,g⟩ := S.get_ok i z d
    change (match S.list[i]? with
      | none => false
      | some s => bif and (Nat.beq p p') (and (Nat.beq m m') (Nat.beq s.e e')) then within b s.b
          else bif F.any (fun q => and (Nat.beq s.e q.1) (and (Nat.beq p q.2.1) (Nat.beq m q.2.2))) then
            within (moved b m 84) s.b
          else false) = true
    rw [q]
    exact g
  | fork i t l u il iu =>
    intro b d
    change (bif and (Nat.ble (at40 b (Nat.mul 2 i)) t) (Nat.ble t (at40 b (Nat.succ (Nat.mul 2 i)))) then
        and (bindN (leftBox b i t) (downS S F e' p' m' l)) (bindN (rightBox b i t) (downS S F e' p' m' u))
      else false) = true at d
    change (bif and (Nat.ble (at40 b (Nat.mul 2 i)) t) (Nat.ble t (at40 b (Nat.succ (Nat.mul 2 i)))) then
        and (bindN (leftBox b i t) (downG S.list F e' p' m' l)) (bindN (rightBox b i t) (downG S.list F e' p' m' u))
      else false) = true
    obtain ⟨c,d⟩ := bif_true d
    rw [c]
    rw [bindN_eq,bindN_eq] at d ⊢
    simp only [Bool.and_eq_true,cond_true] at d ⊢
    exact ⟨il _ d.1,iu _ d.2⟩
/-!
The kernel files every number under its lowest 64 bits. Two cells of a tree of cuts mostly agree there, so in a tree
with thousands of leaves each step would look through thousands of entries. `downT` therefore carries the cell with a
tag of 80 bits below it: `x` stands for the cell `x >>> 80`, and the right half of every cut gets a new bit `w`.
-/

theorem at40_up (x j : ℕ) : at40 x (j+2) = at40 (x >>> 80) j := by
  rw [at40_eq,at40_eq,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← Nat.pow_add]
  congr 3
  ring

theorem leftBox_up (x i t : ℕ) : (leftBox x (Nat.succ i) t) >>> 80 = leftBox (x >>> 80) i t := by
  unfold leftBox
  change (x - (at40 x (2*(i+1)+1) - t) <<< (80*(i+1)+40)) >>> 80 = x >>> 80 - (at40 (x >>> 80) (2*i+1) - t) <<< (80*i+40)
  rw [show 2*(i+1)+1 = (2*i+1)+2 by ring,at40_up]
  generalize at40 (x >>> 80) (2*i+1) - t = d
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    show d*2^(80*(i+1)+40) = 2^80*(d*2^(80*i+40)) by rw [show 80*(i+1)+40 = 80+(80*i+40) by ring,Nat.pow_add]; ring,
    Nat.sub_mul_div]

theorem lor_up {x w : ℕ} (h : w < 2^80) : (x ||| w) >>> 80 = x >>> 80 := by
  rw [Nat.shiftRight_or_distrib,Nat.shiftRight_eq_div_pow w,Nat.div_eq_of_lt h,Nat.or_zero]

theorem rightBox_up {x w : ℕ} (i t : ℕ) (h : w < 2^80) :
    (rightBox (Nat.lor x w) (Nat.succ i) t) >>> 80 = rightBox (x >>> 80) i t := by
  have e : (Nat.lor x w) >>> 80 = x >>> 80 := lor_up h
  generalize Nat.lor x w = y at e ⊢
  rw [← e]
  unfold rightBox
  change (y + (t - at40 y (2*(i+1))) <<< (80*(i+1))) >>> 80 = y >>> 80 + (t - at40 (y >>> 80) (2*i)) <<< (80*i)
  rw [show 2*(i+1) = 2*i+2 by ring,at40_up]
  generalize t - at40 (y >>> 80) (2*i) = d
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    show d*2^(80*(i+1)) = 2^80*(d*2^(80*i)) by rw [show 80*(i+1) = 80+80*i by ring,Nat.pow_add]; ring,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos 80)]

/-- `downS` with a tag below the cell. -/
noncomputable def downT (S : Shelf) (F : List (ℕ × ℕ × ℕ)) (e' p' m' : ℕ) (t : Cut) : ℕ → ℕ → Bool :=
  Cut.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun i p m _ x => S.get (fun s =>
      bif and (Nat.beq p p') (and (Nat.beq m m') (Nat.beq s.e e')) then within (Nat.shiftRight x 80) s.b
          else bif F.any (fun q => and (Nat.beq s.e q.1) (and (Nat.beq p q.2.1) (Nat.beq m q.2.2))) then
            within (moved (Nat.shiftRight x 80) m 84) s.b
          else false) i)
    (fun i t _ _ l u w x =>
      bif and (Nat.ble (at40 x (Nat.mul 2 (Nat.succ i))) t) (Nat.ble t (at40 x (Nat.succ (Nat.mul 2 (Nat.succ i))))) then
        and (bindN (leftBox x (Nat.succ i) t) (l (Nat.div w 2)))
          (bindN (rightBox (Nat.lor x w) (Nat.succ i) t) (u (Nat.div w 2)))
      else false) t

theorem downT_ok {S : Shelf} {F : List (ℕ × ℕ × ℕ)} {e' p' m' : ℕ} :
    ∀ (t : Cut) (w x : ℕ), w < 2^80 → downT S F e' p' m' t w x = true → downS S F e' p' m' t (x >>> 80) = true := by
  intro t
  induction t with
  | leaf i p m => exact fun _ _ _ d => d
  | fork i t l u il iu =>
    intro w x h d
    have h2 : w/2 < 2^80 := lt_of_le_of_lt (Nat.div_le_self _ _) h
    change (bif and (Nat.ble (at40 x (2*i+2)) t) (Nat.ble t (at40 x ((2*i+1)+2))) then
        and (bindN (leftBox x (Nat.succ i) t) (downT S F e' p' m' l (Nat.div w 2)))
          (bindN (rightBox (Nat.lor x w) (Nat.succ i) t) (downT S F e' p' m' u (Nat.div w 2)))
      else false) = true at d
    rw [at40_up,at40_up] at d
    change (bif and (Nat.ble (at40 (x >>> 80) (2*i)) t) (Nat.ble t (at40 (x >>> 80) (2*i+1))) then
        and (bindN (leftBox (x >>> 80) i t) (downS S F e' p' m' l)) (bindN (rightBox (x >>> 80) i t) (downS S F e' p' m' u))
      else false) = true
    obtain ⟨c,d⟩ := bif_true d
    rw [c]
    rw [bindN_eq,bindN_eq] at d ⊢
    simp only [Bool.and_eq_true,cond_true] at d ⊢
    have a := il _ _ h2 d.1
    have b := iu _ _ h2 d.2
    rw [leftBox_up] at a
    rw [rightBox_up i t h] at b
    exact ⟨a,b⟩
end Cert.Net

namespace T30.Assembly.Production
open Cert.Net

theorem coverShelf {c : ℕ} {t : ProofTree} {cut : Cert.Cut} (S : Shelf) (e' p m : ℕ) (F : List (ℕ × ℕ × ℕ))
    (one : t.branches = [(t.root,cut)]) (same : S.list = t.lib) (z : S.sized = true)
    (fit : One.labelsFit c t.e t.root = true) (f : frame t.inv t.e e' p m = true)
    (g : F.all (fun q => image t.inv t.e q.1 q.2.1 q.2.2) = true)
    (d : downT S F e' p m cut (Nat.shiftLeft 1 63) (Nat.shiftLeft t.root 80) = true) : Covers c t := by
  have h := downT_ok cut _ _ (by decide) d
  have r : (Nat.shiftLeft t.root 80) >>> 80 = t.root := by
    change (t.root <<< 80) >>> 80 = t.root
    rw [Nat.shiftLeft_shiftRight]
  rw [r] at h
  exact coverImages e' p m F one fit f g (same ▸ downS_ok z cut _ h)
end T30.Assembly.Production
