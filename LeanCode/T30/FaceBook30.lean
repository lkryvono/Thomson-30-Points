module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import T30.Pilot.Join
public import T30.Twin.Pilot.Join
@[expose] public section
set_option autoImplicit false
open Finset T30 T30.Search
namespace T30.Contracts
noncomputable section
-- Repeated face keys are paid with their multiplicity.
structure Faces (admit : ℕ → List ℕ → Prop) (printed : P.Entry) (b d : ℕ) where
  pay : ℕ → ℕ
  entry : ∀ k v, printed k v → v ≤ pay k
  bound : ∀ t ks, admit t ks → ks.length ≤ 58 →
    t + (ks.map pay).sum ≤ b + d*ks.length
theorem Faces.ok {a p b d} (x : Faces a p b d) : P.TableOK a p b d := by
  intro t l ha hlen h
  have u := x.bound t _ ha (by simpa using hlen)
  rw [List.length_map] at u
  refine le_trans (Nat.add_le_add_left ?_ t) u
  clear ha u hlen
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (x.entry _ _ (h a (by simp))) (ih (fun q m => h q (by simp [m])))

end
end T30.Contracts
