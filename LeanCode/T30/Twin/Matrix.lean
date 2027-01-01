module
meta import T30Reader
public import T30.Twin.TreeCount

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace T30.Twin.Search.Packed

def rows (s : State30) (j : Nat) : Nat := if j<30 then col s (qCol j) else 0
def revs (w : Nat) (s : State30) := trans w (rows s) 5
def adj (w : Nat) (s : State30) (j : Nat) := rows s j ||| revs w s j
def degree (w : Nat) (s : State30) := pack5 ((List.range 31).map (adj w s))

theorem testRow (s : State30) (i j k : Nat) (hj : j<31) (hk : k<32) :
    (j<30 ∧ test (payload s i (qCol j)) k) ↔ bit (rows s j) i k = true := by
  have known : ∀ a : Fin 31, keep (qCol a.val) = true := by decide +kernel
  have bitEq := atSource s i (qCol j) (known ⟨j,hj⟩) ⟨k,hk⟩
  by_cases sm : j<30
  · rw [rows,if_pos sm,and_iff_right sm]
    exact ⟨fun ⟨_,h⟩ => bitEq.symm.trans h,fun h => ⟨hk,bitEq.trans h⟩⟩
  simp [rows,sm,bit]

variable {t : Tables30} {s : State30} {v : View} {w i j k : Nat}
theorem atDart (e : Encoded t (payload s i) v) (hj : j<31) (hk : k<31) :
    bit (rows s j) i k = true ↔ v.dart j k := by
  rw [←testRow _ _ _ _ hj (by omega),e.rows]
  simp [hj,hk]

theorem atEdge (e : Encoded t (payload s i) v) (hi : i<w) (hj : j<31) (hk : k<31) :
    bit (adj w s j) i k = true ↔ v.adj k j := by
  have a : bit (adj w s j) i k = (bit (rows s j) i k || bit (rows s k) i j) := by
    have eq := transpose hi (show j<32 by omega) (show k<32 by omega) (rows s)
    unfold bit at *
    rw [adj,revs,Nat.testBit_or,eq]
  rw [a,Bool.or_eq_true,atDart e hj hk,atDart e hk hj]
  exact or_comm

theorem asFilter (i k : Nat) (f : Nat → Nat) (xs : List Nat) :
    pop i k (xs.map f) = (xs.filter fun j => bit (f j) i k).length := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    simp only [pop,List.map_cons,List.sum_cons,List.filter_cons] at *
    rw [ih,weight]
    cases bit (f u) i k <;> simp [Nat.add_comm]

theorem adjLow (e : Encoded t (payload s i) v) (h : v.adj k j) : j < 31 := by
  rcases h with d|d
  · exact ((e.rows _ _).mp d).2.1
  · exact ((e.rows _ _).mp d).1

theorem degreeExact (e : Encoded t (payload s i) v) (hi : i<w) (hk : k<31)
    (used : k<v.n) : total i k (degree w s) = v.drawn k := by
  obtain ⟨ns,nd,eq,len⟩ := e.degree k used
  rw [degree,countEq i k _ (by simp),asFilter,len]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) nd).mpr
  intro j
  rw [List.mem_filter,List.mem_range,eq]
  exact ⟨fun ⟨hj,h⟩ => (atEdge e hi hj hk).mp h,fun h => ⟨adjLow e h,(atEdge e hi (adjLow e h) hk).mpr h⟩⟩

theorem thresholdExact {u : Target} (R : Real u v) (e : Encoded t (payload s i) v)
    (hi : i<w) (used : k<v.n) {g : Nat} (lo : 3≤g) (high : g≤8) :
    bit (threshold (degree w s) g) i k = true ↔ g ≤ v.drawn k := by
  have hk := Nat.lt_of_lt_of_le used R.size
  have eq := degreeExact e hi hk used
  have small := Nat.le_trans (R.bounded used).1 (u.degrees k hk).2
  obtain ⟨eight,rest⟩ := digits i k (degree w s)
  rw [eq] at eight rest
  by_cases q : g = 8
  · exact q.symm ▸ eight
  · exact rest small _ lo (by omega)

end T30.Twin.Search.Packed
