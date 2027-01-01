module
meta import T30Reader
public import T30.Lookup
public import T30.Twin.Core.Model

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
namespace T30.Twin.Search
open Net

def field (x first width : Nat) := (x >>> first) &&& (2^width-1)
def proposed (b : Size30) (d : Data30) (j : Nat) :=
  field d.bill (96*b.terms+32*j) 24

theorem fieldCongr {x y i j w : Nat}
    (h : ∀ a, a < w → x.testBit (i+a) = y.testBit (j+a)) :
    field x i w = field y j w := by
  apply Nat.eq_of_testBit_eq
  intro a
  simp only [field,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  by_cases q : a < w
  · rw [h a q]
  · simp [q]

theorem fieldsAgree {s : Size30} {d : Data30} {q i z : Nat} (h : Match s d q i z) :
    field d.price (64*z) 29 = field q (32*i) 29 ∧
    field d.price (64*z+29) 24 = proposed s d i := by
  constructor
  · apply fieldCongr
    intro a ha
    rw [h.2.2 a (by omega),word,if_pos ha]
  · apply fieldCongr
    intro a ha
    rw [Nat.add_assoc,h.2.2 (29+a) (by omega),word,if_neg (by omega),fromBill,Nat.add_sub_cancel_left,
        Nat.add_assoc]

abbrev KeyMeaning := Target → Nat → Nat → Nat → Prop
-- Semantic input for the P13/P16 keys, independent of routing or replay.
def Admissible {fam : Target → Prop} (prices : ∀ T, fam T → Prices T)
    (allowed : KeyMeaning) (s : Size30) (d : Data30) :=
  ∀ T (h : fam T) lane c z, lane < 4 → c < 31 → z < s.entries → tagged d.price z →
    allowed T lane c (field d.price (64*z) 29) →
    field d.price (64*z+29) 24 ≤ (prices T h).fee lane c

-- The remaining bridge from tw_bill30 has no table or price hypothesis.
-- It must read distinct centers, validate their cyclic neighbor lists
-- and recover a strict sum of the low 24 bits of their proposed fees.
def Charged (allowed : KeyMeaning) (s : Size30) (d : Data30) (q : Nat) (T : Target) : Prop :=
  ∃ (lane : Nat) (centers : List Nat) (pos : Nat → Nat),
    lane < 4 ∧ centers.Nodup ∧ (∀ c ∈ centers, c < 31) ∧
    (∀ c ∈ centers, pos c < s.terms ∧ allowed T lane c (field q (32*pos c) 29)) ∧
    10000000 < (centers.map (fun c => proposed s d (pos c))).sum

theorem discharge {fam : Target → Prop} {prices : ∀ T, fam T → Prices T}
    {allowed : KeyMeaning} {s : Size30} {d : Data30} {q : Nat}
    (table : Admissible prices allowed s d) (located : ∀ i, i < s.terms → ∃ z, Match s d q i z)
    (T : Target) (h : fam T) (pay : Charged allowed s d q T) : StarWitness (prices T h) := by
  obtain ⟨l,cs,idx,hl,nd,sm,ok,paid⟩ := pay
  refine ⟨l,cs,fun c => proposed s d (idx c),hl,nd,sm,?_,paid⟩
  intro c hc
  obtain ⟨hi,meaning⟩ := ok c hc
  obtain ⟨z,hz⟩ := located (idx c) hi
  obtain ⟨key,fee⟩ := fieldsAgree hz
  change proposed s d (idx c) ≤ _
  rw [← fee]
  exact table T h l c z hl (sm c hc) hz.1 hz.2.1 (key.symm ▸ meaning)

noncomputable def query (t : Tables30) (s : Size30) (d : Data30) :=
  (tw_price30 t s d (tw_levels30 t d s.levels)).key

theorem searchExclusion (t : Tables30) (b : Size30) (d : Data30) (fam : Target → Prop)
    (ok : tw_check30 t b d = 0)
    (turns : ∀ n, n < b.levels → ChoiceBridge t fam (tw_levels30 t d n))
    (advance : ∀ n, n < b.levels →
      ApplyOne (Possible t fam) (Extendible t fam) t (tw_levels30 t d n))
    (faces : ∀ n, n < b.levels → let z := output t (tw_levels30 t d n);
      NoPayment (Possible t fam) z z.paid)
    (prices : ∀ T, fam T → Prices T) (allowed : KeyMeaning)
    (table : Admissible prices allowed b d)
    (small : NarrowKeys b.terms (query t b d))
    (charged : ∀ n, n < b.levels → let z := output t (tw_levels30 t d n);
      ∀ i T v, Live z.dying i → fam T → Real T v → Encoded t (payload z i) v →
        Charged allowed b d (query t b d) T) :
    ¬ Possible t fam (payload (root30 d.root) 0) := by
  apply conditionalExclusion t b d fam ok turns advance faces prices
  intro n hn z i T v live ht r e
  exact discharge table (lookupMatches b d _ (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp ok).2).2 small) T ht (charged n hn i T v live ht r e)

end T30.Twin.Search
