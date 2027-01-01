module
public import T30.Scan30.DoubleCore
@[expose] public section
open T30.Search T30.Twin.Search T30.Twin.Search.Packed
namespace T30.Twin.Search.Packed.Pilot.Batch
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000

def trim (o : Offer) : Offer := {o with nstars := 0, stars := 0}

theorem tag {t : Tables30} {Ω : Family} {o : Offer}
    (a : o.nstars=1) (b : o.stars=9223372036854775808)
    (h : Due t Ω (trim o)) : Due t Ω o := by
  intro T v hv p
  obtain ⟨rot,_,faces⟩ := h T v hv p
  refine ⟨rot,?_,faces⟩
  intro lane _ cs _ _ q f e
  have z : cs.map f = cs.map (fun _ => 0) := by
    refine List.map_congr_left ?_
    intro i hi
    obtain ⟨j,l,_,_,w⟩ := (e i hi).2
    change j < o.nstars at l
    rw [a] at l
    have r : j=0 := by omega
    subst j
    rw [←w,b]
    decide +kernel
  rw [z]
  have aux (l : List Nat) : (l.map (fun _ => (0 : Nat))).sum = 0 := by
    induction l with
    | nil => rfl
    | cons h t ih => simp only [List.map_cons,List.sum_cons,ih,Nat.zero_add]
  rw [aux];decide

theorem singleTag {t : Tables30} {o : Offer}
    (h : Proved t o) (a : o.nstars=1) (b : o.stars=9223372036854775808) :
    Proved t (trim o) := by
  intro Ω A p u
  exact h A (tag a b p) u

theorem manyTag {t : Tables30} {o : Offer} {n : Nat}
    (h : Many n t o) (a : o.nstars=1) (b : o.stars=9223372036854775808) :
    Many n t (trim o) := by
  intro Ω A p
  exact h A (tag a b p)
end
end T30.Twin.Search.Packed.Pilot.Batch
end
