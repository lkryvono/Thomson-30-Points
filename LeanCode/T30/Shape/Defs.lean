module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation

/-!
# The definitions of the symmetry group and of the polyhedron

The definitions of `Showcase.lean` that describe the shape of the minimizer, word for word, and the
order of the labels in `Showcase.lean`.
-/

@[expose] public section
noncomputable section
namespace T30.Shape

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- The label in the proof of the point with the label `i` in `Showcase.lean`. -/
def order : Fin 30 → Fin 30 :=
  ![16, 11, 0, 13, 17, 25, 1, 15, 7, 22, 2, 18, 29, 6, 3, 28, 26, 19, 4, 5,
    10, 9, 8, 14, 21, 12, 20, 27, 23, 24]

/-- The rotations by `π` about the three coordinate axes: `halfTurn 0` is `(x, y, z) ↦ (x, -y, -z)`,
`halfTurn 1` is `(x, y, z) ↦ (-x, y, -z)` and `halfTurn 2` is `(x, y, z) ↦ (-x, -y, z)`. -/
def halfTurn : Fin 3 → Point → Point :=
  ![fun v => !₂[v 0, -v 1, -v 2], fun v => !₂[-v 0, v 1, -v 2], fun v => !₂[-v 0, -v 1, v 2]]

/-! ## The symmetry group -/

/-- The map `f` of `ℝ³` is a symmetry of the configuration `Z`: it maps the set of the points of
`Z` onto itself. Here `Set.range Z` is the set `{Z 0, …, Z 29}` of the points of `Z`, and
`f '' S` is the image of the set `S` under `f`. -/
def IsSymmetry (f : Point → Point) (Z : Fin 30 → Point) : Prop :=
  f '' Set.range Z = Set.range Z

/-- The symmetry group of `Z` is the group `D₂` of order four that consists of the identity and of
the rotations by `π` about the three coordinate axes: the three half-turns are symmetries of `Z`,
and every orthogonal transformation that is a symmetry of `Z` is the identity or one of them. In
particular, no reflection is a symmetry of `Z`. Here `⇑U` is the orthogonal transformation `U` as a
map of `ℝ³`, and `id` is the identity. -/
def HasSymmetryGroupD2 (Z : Fin 30 → Point) : Prop :=
  (∀ k, IsSymmetry (halfTurn k) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ⇑U = id ∨ ∃ k, ⇑U = halfTurn k

/-! ## The polyhedron -/

/-- The 84 edges of the polyhedron, as pairs of labels. -/
def edges : List (Fin 30 × Fin 30) :=
  [(0, 6), (0, 7), (0, 10), (0, 11), (0, 24), (0, 25), (1, 8), (1, 9), (1, 12), (1, 13), (1, 22),
   (1, 23), (2, 4), (2, 9), (2, 17), (2, 18), (2, 20), (2, 22), (3, 5), (3, 8), (3, 16), (3, 19),
   (3, 21), (3, 23), (4, 7), (4, 15), (4, 18), (4, 20), (4, 24), (5, 6), (5, 14), (5, 19), (5, 21),
   (5, 25), (6, 11), (6, 19), (6, 25), (6, 27), (7, 10), (7, 18), (7, 24), (7, 26), (8, 13),
   (8, 21), (8, 23), (8, 29), (9, 12), (9, 20), (9, 22), (9, 28), (10, 14), (10, 25), (10, 26),
   (11, 15), (11, 24), (11, 27), (12, 16), (12, 23), (12, 28), (13, 17), (13, 22), (13, 29),
   (14, 21), (14, 25), (14, 26), (14, 29), (15, 20), (15, 24), (15, 27), (15, 28), (16, 19),
   (16, 23), (16, 27), (16, 28), (17, 18), (17, 22), (17, 26), (17, 29), (18, 26), (19, 27),
   (20, 28), (21, 29), (26, 29), (27, 28)]

/-- The 56 triangular faces of the polyhedron, as triples of labels. -/
def triangles : List (Fin 30 × Fin 30 × Fin 30) :=
  [(0, 6, 11), (0, 6, 25), (0, 7, 10), (0, 7, 24), (0, 10, 25), (0, 11, 24), (1, 8, 13), (1, 8, 23),
   (1, 9, 12), (1, 9, 22), (1, 12, 23), (1, 13, 22), (2, 4, 18), (2, 4, 20), (2, 9, 20), (2, 9, 22),
   (2, 17, 18), (2, 17, 22), (3, 5, 19), (3, 5, 21), (3, 8, 21), (3, 8, 23), (3, 16, 19),
   (3, 16, 23), (4, 7, 18), (4, 7, 24), (4, 15, 20), (4, 15, 24), (5, 6, 19), (5, 6, 25),
   (5, 14, 21), (5, 14, 25), (6, 11, 27), (6, 19, 27), (7, 10, 26), (7, 18, 26), (8, 13, 29),
   (8, 21, 29), (9, 12, 28), (9, 20, 28), (10, 14, 25), (10, 14, 26), (11, 15, 24), (11, 15, 27),
   (12, 16, 23), (12, 16, 28), (13, 17, 22), (13, 17, 29), (14, 21, 29), (14, 26, 29), (15, 20, 28),
   (15, 27, 28), (16, 19, 27), (16, 27, 28), (17, 18, 26), (17, 26, 29)]

/-- The points of `Z` with a label in `S` form a face of the convex hull of `Z`: there is a plane
`⟨u, p⟩ = c` with all points of `Z` on one side, `⟨u, Z i⟩ ≤ c`, that contains the points with a
label in `S` and no other point of `Z`, and `S` is not empty. Here `inner ℝ u p` is the inner
product `⟨u, p⟩` of `ℝ³`. -/
def IsFace (Z : Fin 30 → Point) (S : Set (Fin 30)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

/-- The convex hull of `Z` is a polyhedron with the 30 vertices `Z 0, …, Z 29`, the 84 edges of the
list `edges` and the 56 triangular faces of the list `triangles`: the faces of `Z` in the sense of
`IsFace` are its single points, the pairs of `edges` and the triples of `triangles`, and no other
sets. -/
def IsPolyhedron (Z : Fin 30 → Point) : Prop :=
  ∀ S : Set (Fin 30), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})

end T30.Shape
