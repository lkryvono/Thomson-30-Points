module
public import T30.QPublic
@[expose] public section
noncomputable section
namespace T30.Exit6
set_option maxHeartbeats 1500000

structure Slices where
  read : Nat → List Nat
  words : List Nat
namespace Slices
def small (l : List Nat) : Slices := ⟨fun _ => l,l⟩
def join (k : Nat) (a b : Slices) : Slices :=
  ⟨fun i => bif Nat.blt i k then a.read i else b.read i,a.words ++ b.words⟩
def Good (x : Slices) := Roster x.words ∧ ∀ i, ∀ n ∈ x.read i, n ∈ x.words
theorem one {l : List Nat} (h : Roster l) : (small l).Good := ⟨h,fun _ _ m => m⟩
theorem step {a b : Slices} (k : Nat) (h : a.Good) (u : b.Good) : (join k a b).Good := by
  constructor
  · change (a.words ++ b.words).all shape = true
    rw [List.all_append,h.1,u.1]
    rfl
  · intro i n e
    change n ∈ (bif Nat.blt i k then a.read i else b.read i) at e
    apply List.mem_append.mpr
    cases t : Nat.blt i k <;> rw [t] at e
    · exact .inr (u.2 _ _ e)
    · exact .inl (h.2 _ _ e)

abbrev Keys := List (Nat × Nat × Hit)
def oneHit (x : Slices) (j : Job) (v : Nat × Nat × Hit) :=
  match (x.read (v.2.1 / 80))[v.2.1 % 80]? with
  | none => false
  | some n => Nat.beq v.2.2.code n && j.quick (v.1,v.2.2)
def part (x : Slices) (j : Job) (l : Keys) := l.all (x.oneHit j)
theorem more {x : Slices} {j : Job} {a b : Keys} (h : x.part j a = true) (u : x.part j b = true) :
    x.part j (a++b) = true := by
  unfold part at *
  rw [List.all_append,h,u]
  rfl
theorem bound {x : Slices} (h : x.Good) {j : Job} {l : Keys}
    (a : x.part j l = true) (e : l.map Prod.fst = j.exits) : j.Bound x.words := by
  have v (p : Nat × Nat × Hit) (m : p ∈ l) :
      p.2.2.code ∈ x.words ∧ j.quick (p.1,p.2.2) = true := by
    have r := List.all_eq_true.mp a p m
    unfold oneHit at r
    split at r
    · contradiction
    · rename_i n q
      rw [Bool.and_eq_true,Nat.beq_eq] at r
      exact ⟨r.1.symm ▸ h.2 _ _ (List.mem_of_getElem? q),r.2⟩
  refine ⟨l.map (fun p => (p.1,p.2.2)),?_,?_,?_⟩
  · rw [List.map_map];exact e
  · apply List.all_eq_true.mpr
    intro w m
    obtain ⟨p,b,rfl⟩ := List.mem_map.mp m
    exact (v p b).2
  · apply List.all_eq_true.mpr
    intro w m
    obtain ⟨p,b,rfl⟩ := List.mem_map.mp m
    exact List.contains_iff_mem.mpr (v p b).1
end Slices
end T30.Exit6
end
