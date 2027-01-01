module
public import T30.R6.Reduce
public import T30.R6.Assembly

/-!
Short distances in a minimizer. The distances of two disjoint pairs of points have a sum above 1.055
(`disjoint_of_min`), and two points at a distance of at most 1.049 have a common neighbour in the hull
(`common_of_min`).
-/

@[expose] public section
namespace T30
open CaseGeometry

theorem low_of_min {Y : Config} (hy : minimizes Y) : energy Y ≤ Two.U := by
  unfold Two.U; linarith [Orbit.minimum_ceiling hy]

theorem disjoint_of_min {Y : Config} (hy : minimizes Y) {i j k l : Label}
    (ij : i ≠ j) (kl : k ≠ l) (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j) :
    1.077 < chord Y i j + chord Y k l :=
  Two.disjoint30 hy (low_of_min hy) (p3 _ hy (stationary_of_minimizes hy)
    (Orbit.minimum_ceiling hy)).sep ij kl ki kj li lj

theorem common_of_min {Y : Config} {A : Faceted Y} (hy : minimizes Y) (g : Ready30 A)
    {i j : Label} (ij : i ≠ j) (d : chord Y i j ≤ 1.071) : ∃ k, A.Edge i k ∧ A.Edge j k :=
  Neighbor.common30 hy (p3 _ hy (stationary_of_minimizes hy)
    (Orbit.minimum_ceiling hy)) (low_of_min hy) g.geo.contact ij d

theorem common_for_classify : Assembly.Common := by
  intro Y A hy _ g i j ij _ none
  exact le_of_not_gt fun h => none (common_of_min hy g ij h.le)
end T30
