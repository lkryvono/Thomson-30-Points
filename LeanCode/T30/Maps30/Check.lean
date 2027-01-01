module
public import T30.Plainedge1
public import T30.Quick
public import T30.MixNat
public import T30.Certificates.Maps30.Rest

/-!
# Every triangulation of the search has a certificate

`Fate s` says what happens to a triangulation with the code `s`: the label table excludes it, or it
belongs to the list `kept` of `Maps30.Rest` that is treated with edge lengths. `check` runs through a list
of codes and a list of certificates in parallel, so no code is written twice and no order has to be trusted.
-/

@[expose] public section
namespace Maps30
open T30.Labels

/-- The numbers of the certificate: one row of the label table for every face, a mixture of rows, or the place in `kept`. -/
inductive Cert where
  | plain (w e : Nat)
  | mix (d w e l : Nat)
  | rest (i : Nat)

def one (s : Nat) : Cert → Bool
  | .plain w e => Plain.quick edge1Plain ⟨s,w,e⟩
  | .mix d w e l => Mix.priced edge1Plain ⟨s,d,w,e,l⟩
  | .rest i => Nat.beq s (kept.getD i 0) && Nat.blt 0 s

def check : List Nat → List Cert → Bool
  | [], [] => true
  | s::ss, c::cs => one s c && check ss cs
  | _, _ => false

end Maps30
end
