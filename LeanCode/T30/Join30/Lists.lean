module
public import T30.Scan30.Lists
public import T30.Maps30.Link

/-! The lists of triangulations that the searches leave are the lists with certificates. -/

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace T30.Join30
open T30.Closing
theorem every {p : List Nat → Prop} {l : List Nat} {r : List (List Nat)} (a : p l) (b : ∀ x ∈ r, p x) : ∀ x ∈ l :: r, p x :=
  fun x h => (List.mem_cons.1 h).elim (fun e => e ▸ a) (b x)
theorem within : ∀ l ∈ lists, ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k :=
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C0_0_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C1_0_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C2_0_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C3_0_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C0_1_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C1_1_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C2_1_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C3_1_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C0_2_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C1_2_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C2_2_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C3_2_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C0_3_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C1_3_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C2_3_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C3_3_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C4_3_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C0_4_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C1_4_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C2_4_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C3_4_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C2_5_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C3_5_0.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C0_0_1.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C1_0_1.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C2_0_1.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C0_1_1.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C1_1_1.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C2_1_1.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C1_2_1.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C2_2_1.within <|
  every (p := fun l => ∀ i ∈ l, ∃ k ∈ Maps30.classes, i ∈ k) Maps30.C3_2_1.within <|
  fun _ h => absurd h List.not_mem_nil
end T30.Join30
end
