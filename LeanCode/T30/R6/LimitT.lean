module
public import T30.R6.PlaneT
public import T30.R6.Checks
public import T30.R6.Degrees

/-!
# At most two vertices have eight neighbours

`ceiling`: the price table `T` excludes a hull with three or more vertices of degree 8.
-/

@[expose] public section
namespace T30.Wide.T
open Rims CaseGeometry Face Finset Assembly
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
theorem ceiling (faces : Faces B.plane) (verified : Many B.plane L) : P12 := by
  intro Y A hy b g hi
  by_contra! h
  have card : (univ : Finset Label).card = 30 := by simp [Label]
  exact many faces verified A hy b g hi (show 3 ≤ _ from h)
    (by change _ ≤ 30; rw [← card]; exact card_le_univ _)
end
end T30.Wide.T
