module
public import T30.Twin.Pilot.Join
public import T30.Twin.Entry
@[expose] public section
open T30.Search
namespace T30.Twin.Search.Packed.Pilot
inductive Fees where
  | none
  | key (n : Nat)
  | join (a b : Fees)

def Fees.keys : Fees → List Nat
  | .none => []
  | .key n => [n]
  | .join a b => a.keys ++ b.keys

def Fees.promise (p : P.Entry) : Fees → Prop
  | .none => True
  | .key n => p n 10000001
  | .join a b => a.promise p ∧ b.promise p

theorem Fees.recover (p : P.Entry) (f : Fees)
    (h : ∀ k ∈ f.keys, p k 10000001) : f.promise p := by
  induction f with
  | none => exact True.intro
  | key n => exact h n (List.mem_singleton_self _)
  | join a b ia ib =>
    exact ⟨ia fun k hk => h k (List.mem_append_left _ hk),
           ib fun k hk => h k (List.mem_append_right _ hk)⟩
end T30.Twin.Search.Packed.Pilot
