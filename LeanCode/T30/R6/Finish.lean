module
public import T30.R6.P11
public import T30.R6.P12
public import T30.R6.Pair30

/-!
# The degrees of the vertices

`degrees_of_min`: in the convex hull of a minimizer every vertex has at most eight neighbours, and at most
2 vertices have eight.
-/

@[expose] public section

namespace T30
open CaseGeometry
theorem degrees_of_min {Y : Config} {A : Faceted Y} (hy : minimizes Y) (g : Ready30 A) :
    (∀ i, (A.neighbors i).card ≤ 8) ∧ (Assembly.eight A).card ≤ 2 := by
  have b := p3 _ hy (stationary_of_minimizes hy) (Orbit.minimum_ceiling hy)
  have hi := degree30 A hy b g
  exact ⟨hi,eights30 A hy b g hi⟩
end T30
