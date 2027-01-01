module
public import T30.R6.FacesT
public import T30.R6.LimitT

/-!
In the convex hull of a minimizer at most two vertices have eight neighbours.
-/

public section
namespace T30
open Wide.T
theorem eights30 : Assembly.P12 := ceiling continuous certified
end T30
