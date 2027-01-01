module
public import T30.BoxJoin

/-! Lists of paid boxes, put together from parts. -/
@[expose] public section
namespace T30.Assembly.Production

theorem listNil : ∀ z ∈ ([] : List Cert.Stamp), Pay8 z := fun _ h => nomatch h
theorem listCons {x : Cert.Stamp} {xs : List Cert.Stamp} (h : Pay8 x) (t : ∀ z ∈ xs, Pay8 z) : ∀ z ∈ x :: xs, Pay8 z := by
  intro z m
  rcases List.mem_cons.mp m with e | e
  · exact e ▸ h
  · exact t z e
theorem listBoth {xs ys : List Cert.Stamp} (a : ∀ z ∈ xs, Pay8 z) (b : ∀ z ∈ ys, Pay8 z) : ∀ z ∈ xs ++ ys, Pay8 z := by
  intro z m
  rcases List.mem_append.mp m with e | e
  · exact a z e
  · exact b z e

end T30.Assembly.Production
