module
public import T30.R6.FacesN

/-!
In the convex hull of a minimizer every vertex has at most eight neighbours.
-/

@[expose] public section
namespace T30
theorem degree30 : Assembly.P11 := Rims.at_most_eight Wide.N.continuous Wide.N.certified
end T30
