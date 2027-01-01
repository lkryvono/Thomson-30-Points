module
public import T30.Maps30.All
public import T30.R6.Assembly

/-!
# The certificates of the triangulations in the form of the final theorem

`attach p`: the plan `p` with two kinds of terminals, its own end points (the triangulations that are treated with
edge lengths) and the triangulations that the label table excludes. `inside`: if all of `kept` are end points of `p`,
then every triangulation of the lists of the search is a terminal. `route` and `labels` are the two facts about the
labels that the final theorem asks for; `labels` needs the theorem about the table, `X3.labelB`.
-/

@[expose] public section
noncomputable section
namespace Maps30
open T30 T30.CaseGeometry T30.Labels T30.Assembly

/-- The plan with the triangulations that the label table excludes. -/
def attach (p : Plan) : Plan :=
  {p with
    terminals := {s | s ∈ p.ends ∨ Deletes edge1 s}
    labels := {z | z.1 = edge1 ∧ Deletes edge1 z.2}}

theorem route (p : Plan) : Route (attach p) := by
  intro s h
  rcases h with e | e
  · exact .inl e
  · exact .inr ⟨edge1,⟨rfl,e⟩,e⟩

theorem labels (p : Plan) (h : ∃ q T, TableOK edge1 q T) : LabelsOK (attach p) := by
  rintro x ⟨e,_⟩
  rw [e]
  exact h

theorem inside {p : Plan} (ends : ∀ s ∈ kept, s ∈ p.ends) {l : List Nat} (hl : l ∈ classes) :
    ∀ s ∈ l, s ∈ (attach p).terminals := by
  intro s hs
  rcases fates l hl s hs with h | h
  · exact .inr h
  · exact .inl (ends s h)

end Maps30
end
end
