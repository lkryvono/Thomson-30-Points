module
import all T30.Certificates.LabelnearA.LabelnearA
import all T30.Certificates.Labeledge.Labeledge1
public import T30.LabelLedger
public import T30.QuickProof
public import T30.Certificates.LabelnearA.LabelnearA
public import T30.Plainedge1
public import T30.R6.Assembly

@[expose] public section

/-! Terminals for the plan are projections of the actual certificates.
Neither an external row number nor a matching of two lists is trusted. -/
namespace T30.Labels.Routing
open Assembly

structure Lists where
  edge : List ℕ
  near : List ℕ

structure Good (r : Lists) : Prop where
  edge : ∀ s ∈ r.edge, Deletes edge1 s
  near : ∀ s ∈ r.near, Deletes nearA s

def attach (p : Plan) (r : Lists) : Plan :=
  {p with
    terminals := {s | s ∈ p.ends ∨ s ∈ r.edge ∨ s ∈ r.near}
    labels := {z | (z.1 = edge1 ∧ z.2 ∈ r.edge) ∨ (z.1 = nearA ∧ z.2 ∈ r.near)}}

theorem route {r : Lists} (h : Good r) (p : Plan) : Route (attach p r) := by
  intro s hs
  rcases hs with e | e | n
  · exact .inl e
  · exact .inr ⟨edge1,.inl ⟨rfl,e⟩,h.edge s e⟩
  · exact .inr ⟨nearA,.inr ⟨rfl,n⟩,h.near s n⟩

theorem labels (p : Plan) (r : Lists)
    (e : ∃ q T, TableOK edge1 q T) (n : ∃ q T, TableOK nearA q T) :
    LabelsOK (attach p r) := by
  intro x hx
  rcases hx with ⟨eq,_⟩ | ⟨eq,_⟩
  · rw [eq]; exact e
  · rw [eq]; exact n

def prepend (first : List (List Plain.Cert)) (r : Lists) : Lists :=
  ⟨codes Plain.Cert.code first ++ r.edge,r.near⟩
theorem prepend_good {first : List (List Plain.Cert)} {r : Lists} (h : Good r)
    (ok : ∀ l ∈ first, l.all (Plain.quick edge1Plain) = true) :
    Good (prepend first r) := by
  refine ⟨?_,h.near⟩
  intro s hs
  rcases List.mem_append.mp hs with m | m
  · intro price T hp Y A σ g b real
    exact codes_valid (fun _ u => Plain.quick_deletes u) ok m hp g b real
  · exact h.edge s m

end T30.Labels.Routing

-- The local theorem audit includes private lemmas.
