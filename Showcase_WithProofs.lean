module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import T30.Signed30.OrbitRoot
import T30.Shape.Group
import T30.Shape.Polyhedron
import T30.Shape.Digits
import T30.Join30.Final

@[expose] public section

/-!
# The Thomson problem for 30 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 30`: the minimizer is unique up to orthogonal transformations
and relabelling of the points. Its symmetries are the identity and the rotations by `π` about three
perpendicular axes. One of the axes passes through two of the points; the other twenty-eight points
form seven orbits of four points. The configuration is determined by fourteen real numbers, which
are the only numbers in a box of side length `10⁻⁸` for which the thirty points are in equilibrium.
The points are the vertices of a convex polyhedron with 84 edges and 56 triangular faces. The
theorem contains the symmetry group, the edges and the faces of the polyhedron, and the fourteen
numbers and the minimal energy to 100 decimal places.

The definitions and the statement are those of `Showcase.lean`, word for word. The proof uses the
modules of the library in the folder `LeanCode`.
-/

noncomputable section

namespace Thomson30Points

open Real

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Thirty distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 30 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 435 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 30 → Point) : ℝ :=
  ∑ i : Fin 30, ∑ j : Fin 30 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 30)` is the type of the permutations of the
labels `0, …, 29`. -/
def Congruent (Y Z : Fin 30 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 30)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 30 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-! ## Two points and seven orbits of four points -/

/-- For `(x, y, z) ≠ 0` the point of the unit sphere in the direction of `(x, y, z)`: the vector
divided by its length `√(x² + y² + z²)`. Here `!₂[x, y, z]` is the Euclidean vector with coordinates
`(x, y, z)`. -/
def direction (x y z : ℝ) : Point :=
  (1 / √(x ^ 2 + y ^ 2 + z ^ 2)) • !₂[x, y, z]

/-- The rotations by `π` about the three coordinate axes: `halfTurn 0` is `(x, y, z) ↦ (x, -y, -z)`,
`halfTurn 1` is `(x, y, z) ↦ (-x, y, -z)` and `halfTurn 2` is `(x, y, z) ↦ (-x, -y, z)`. -/
def halfTurn : Fin 3 → Point → Point :=
  ![fun v => !₂[v 0, -v 1, -v 2], fun v => !₂[-v 0, v 1, -v 2], fun v => !₂[-v 0, -v 1, v 2]]

/-- The thirty points `X t` of the unit sphere for fourteen real numbers `t 0, …, t 13`. The first
line contains the two points of the first axis, with the labels `0, 1`. Each of the other seven
blocks contains the four points in the directions `(x, y, z)`, `(x, -y, -z)`, `(-x, y, -z)` and
`(-x, -y, z)`, which the three half-turns exchange; the labels are `2, 3, 4, 5` in the first block,
`6, 7, 8, 9` in the second block, and so on up to `26, 27, 28, 29`.

In every direction one coordinate is `1` or `-1`, because only the direction matters. So each block
depends on two numbers, and the configuration on `7 · 2 = 14` numbers. Here `![x₀, …, x₂₉]` is the
family with the entries `x₀, …, x₂₉`. -/
def X (t : Fin 14 → ℝ) : Fin 30 → Point :=
  ![direction 1 0 0,               direction (-1) 0 0,
    direction (t 0) 1 (t 1),       direction (t 0) (-1) (-t 1),
    direction (-t 0) 1 (-t 1),     direction (-t 0) (-1) (t 1),
    direction 1 (t 2) (t 3),       direction 1 (-t 2) (-t 3),
    direction (-1) (t 2) (-t 3),   direction (-1) (-t 2) (t 3),
    direction 1 (t 4) (t 5),       direction 1 (-t 4) (-t 5),
    direction (-1) (t 4) (-t 5),   direction (-1) (-t 4) (t 5),
    direction (t 6) (t 7) 1,       direction (t 6) (-t 7) (-1),
    direction (-t 6) (t 7) (-1),   direction (-t 6) (-t 7) 1,
    direction (t 8) 1 (t 9),       direction (t 8) (-1) (-t 9),
    direction (-t 8) 1 (-t 9),     direction (-t 8) (-1) (t 9),
    direction (-1) (t 10) (t 11),  direction (-1) (-t 10) (-t 11),
    direction 1 (t 10) (-t 11),    direction 1 (-t 10) (t 11),
    direction (t 12) (t 13) 1,     direction (t 12) (-t 13) (-1),
    direction (-t 12) (t 13) (-1), direction (-t 12) (-t 13) 1]

/-! ## The fourteen numbers -/

/-- The configuration `Y` is in equilibrium: at every point `Y i` the component of the Coulomb force
in the tangent plane of the sphere vanishes. The force of `Y j` on `Y i` is
`(Y i - Y j) / ‖Y i - Y j‖³`; for points of the unit sphere its component in the tangent plane at
`Y i` is `-(Y j - ⟨Y i, Y j⟩ Y i) / ‖Y i - Y j‖³`, where `⟨u, v⟩ = inner ℝ u v` is the inner
product. (The term with `j = i` is zero.) These are the equations for the critical points of the
energy on the product of thirty spheres. -/
def IsEquilibrium (Y : Fin 30 → Point) : Prop :=
  ∀ i, ∑ j, (1 / ‖Y i - Y j‖ ^ 3) • (Y j - inner ℝ (Y i) (Y j) • Y i) = 0

/-- The lower ends of the fourteen intervals in the next definition. -/
def t₁ : Fin 14 → ℝ :=
  ![-0.32711113, 0.12675351, -0.82501221, -0.49963000, 0.03629682, 0.83475274, 0.44005831,
    -0.60347391, 0.19614149, 0.69895107, 0.71186518, 0.38703435, 0.26198867, 0.25157568]

/-- `t` is a reference point: every `t k` lies in the interval of length `10⁻⁸` that begins at
`t₁ k`, and the thirty points `X t` are in equilibrium. -/
def IsReferencePoint (t : Fin 14 → ℝ) : Prop :=
  (∀ k, t₁ k ≤ t k ∧ t k ≤ t₁ k + 1 / 10 ^ 8) ∧ IsEquilibrium (X t)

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

/-! ## The numbers to 100 decimals -/

/-- Fourteen decimal numbers with 100 decimal places, which approximate the fourteen numbers `t` of the
theorem from below. -/
def t₀ : Fin 14 → ℝ :=
  ![-0.3271111208897044942548828839292363615752563046391751636059114039470284395994853407765699990876691094,
    0.1267535125062514852125427743982023686934224614142815983146176308794690076181811018561459601031602886,
    -0.8250122037565024908864175410487368139266256313254350296539064054213974765800246074869196090474583558,
    -0.4996299929278414415028720730296954244015399712025085100110719663503619618475682140350837539091506828,
    0.0362968239332747774955335493679719623257674181940959413640535005548295768843768067505315654692813563,
    0.8347527415511831316131581446227514804016437018893014707044504833916242952562652803961741620217484568,
    0.4400583137041310032970290057672043309467990235459914373192353957029201465971651170977918637432790537,
    -0.6034739017789113476663871363411309013413568079894160179527774404813310987136980508645203996099309743,
    0.1961414913800722105901826004390013287274485489366433139021740036072238507672714986258577196708436015,
    0.6989510761620205165533664738488207217054226713493824576986143220227730431267394374152779074977345625,
    0.7118651855060531248469107113831072550018994161055234426159483772121255019010697229637932678525225877,
    0.3870343564085073151468730478129976304441309888935521469487296283113022474741491648037226500700163503,
    0.2619886724563601835652742881450620882394572144796805639437009360537747494043131631947859755225482786,
    0.2515756821232144599670702374195854349727011797264434475814830189307451228135876037393936252907871602]

/-- A decimal number with 100 decimal places, which approximates the minimal energy from below. -/
def E₀ : ℝ :=
  359.6039459037634589794310471086455626306469141722856728574955515505779926364446942607167810748090493035

/-! ## The proof

The module `T30.Join30.Final` proves the proposition `Thomson30.Statement` of the module
`T30.Signed30.Showcase`, which describes the same configuration in the notation of the proof, with
another order of the labels. The modules `T30.Shape.Group`, `T30.Shape.Polyhedron` and
`T30.Shape.Digits` prove the statements about the symmetry group, the polyhedron and the decimals.
The lemmas below translate the definitions of these modules into those of this file. -/

/-- A direction is the vector divided by its norm. -/
private theorem direction_eq (x y z : ℝ) :
    direction x y z = ‖(!₂[x, y, z] : Point)‖⁻¹ • (!₂[x, y, z] : Point) := by
  rw [direction, one_div, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

/-- The label in the proof of the point with the label `i`. -/
private def order : Fin 30 → Fin 30 :=
  ![16, 11, 0, 13, 17, 25, 1, 15, 7, 22, 2, 18, 29, 6, 3, 28, 26, 19, 4, 5, 10, 9, 8, 14, 21, 12,
    20, 27, 23, 24]

/-- The change of the labels as a permutation. -/
private def relabel : Equiv.Perm (Fin 30) :=
  Equiv.ofBijective order (by rw [← Finite.injective_iff_bijective]; decide)

/-- The points `X t` are the points of the proof, in the order `relabel`. -/
private theorem X_eq (t : Fin 14 → ℝ) : X t = Thomson30.X t ∘ relabel := by
  funext i
  fin_cases i <;> exact direction_eq _ _ _

/-- The equations of equilibrium are those of the proof, in every order of the labels. -/
private theorem isEquilibrium_iff (Y : Fin 30 → Point) (σ : Equiv.Perm (Fin 30)) :
    IsEquilibrium (Y ∘ σ) ↔ Thomson30.Stationary Y := by
  have h (i : Fin 30) :
      (∑ j, (1 / ‖Y (σ i) - Y (σ j)‖ ^ 3) • (Y (σ j) - inner ℝ (Y (σ i)) (Y (σ j)) • Y (σ i))) =
        ∑ j, (‖Y (σ i) - Y j‖⁻¹) ^ 3 • (Y j - inner ℝ (Y (σ i)) (Y j) • Y (σ i)) := by
    simp only [one_div, ← inv_pow]
    exact Equiv.sum_comp σ
      (fun j => (‖Y (σ i) - Y j‖⁻¹) ^ 3 • (Y j - inner ℝ (Y (σ i)) (Y j) • Y (σ i)))
  simp only [IsEquilibrium, Thomson30.Stationary, Function.comp_apply, h]
  exact σ.forall_congr_left.trans (by simp)

/-- The box is the box of the proof. -/
private theorem box_iff (t : Fin 14 → ℝ) :
    (∀ k, t₁ k ≤ t k ∧ t k ≤ t₁ k + 1 / 10 ^ 8) ↔ Thomson30.InBox t := by
  refine forall_congr' fun k => ?_
  have h : t₁ k = (Thomson30.lower k : ℝ) / 100000000 := by
    fin_cases k <;> norm_num [t₁, Thomson30.lower]
  have h' : t₁ k + 1 / 10 ^ 8 = ((Thomson30.lower k : ℝ) + 1) / 100000000 := by
    rw [h]; ring
  rw [h', h]

/-- A reference point is a reference point of the proof. There it is part of the definition that the
thirty points are distinct; `Signed30.Orbit.regular` proves this for all points of the box. -/
private theorem isReferencePoint_iff (t : Fin 14 → ℝ) :
    IsReferencePoint t ↔ Thomson30.IsReference t := by
  rw [IsReferencePoint, box_iff, X_eq, isEquilibrium_iff]
  exact ⟨fun h => ⟨h.1, Signed30.Orbit.regular (Signed30.Orbit.fit_large
      (Signed30.Orbit.near_of_box h.1)), h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- Congruence does not depend on the order of the labels. -/
private theorem congruent_iff (Y Z : Fin 30 → Point) (σ : Equiv.Perm (Fin 30)) :
    Congruent Y (Z ∘ σ) ↔ Thomson30.Congruent Y Z := by
  constructor
  · rintro ⟨U, τ, h⟩
    exact ⟨U, τ.trans σ, h⟩
  · rintro ⟨U, τ, h⟩
    exact ⟨U, τ.trans σ.symm, fun i => by simpa using h i⟩

/-- A unique minimizer remains a unique minimizer in every order of the labels. -/
private theorem isUniqueMinimizer {Z : Fin 30 → Point} (h : Thomson30.IsUniqueMinimizer Z)
    (σ : Equiv.Perm (Fin 30)) : E (Z ∘ σ) = Thomson30.E Z ∧ IsUniqueMinimizer (Z ∘ σ) := by
  have conf : IsConfiguration (Z ∘ σ) := ⟨fun i => h.1.1 (σ i), h.1.2.comp σ.injective⟩
  have energy : E (Z ∘ σ) = Thomson30.E Z :=
    (h.2 _ conf).2.2 ⟨LinearIsometryEquiv.refl ℝ Point, σ, fun _ => rfl⟩
  refine ⟨energy, conf, fun Y hY => ?_⟩
  rw [energy, congruent_iff]
  exact h.2 Y hY

/-- The decimal numbers of this file are those of the library. -/
private theorem t₀_eq (k : Fin 14) : t₀ k = (T30.Shape.Digit.digits k : ℝ) / 10 ^ 100 := by
  fin_cases k <;> norm_num [t₀, T30.Shape.Digit.digits]

private theorem E₀_eq : E₀ = (T30.Shape.Digit.energyDigits : ℝ) / 10 ^ 100 := by
  norm_num [E₀, T30.Shape.Digit.energyDigits]

/-! ## The main theorem -/

/-- **The Thomson problem for 30 points.** There are fourteen real numbers `t = (t 0, …, t 13)`
with the following properties.

* Each `t k` lies strictly between `t₀ k` and `t₀ k + 10⁻¹⁰⁰`.
* `t` is the only reference point: it is the only point of the box
  `t₁ k ≤ t k ≤ t₁ k + 10⁻⁸`, `k = 0, …, 13`, for which the thirty points `X t` are in
  equilibrium. This determines the numbers.
* `X t` is a configuration of 30 distinct points on the unit sphere, every such configuration `Y`
  satisfies `E (X t) ≤ E Y`, and equality holds exactly when `Y` arises from `X t` by an orthogonal
  transformation and a relabelling of the points. That the 30 points are distinct is part of the
  assertion, and it is proved, not assumed.
* The symmetry group of `X t` is the group `D₂` of order four: the identity and the rotations by `π`
  about the three coordinate axes map the set of the points of `X t` onto itself, and they are the
  only orthogonal transformations with this property.
* The convex hull of `X t` is a polyhedron with 30 vertices, 84 edges and 56 triangular faces: a
  plane that has all points of `X t` on one side and contains one of them contains exactly one of
  them, or the two points of one of the 84 edges, or the three points of one of the 56 triangles,
  and each of these sets occurs.
* The minimal energy `E (X t)` lies strictly between `E₀` and `E₀ + 10⁻¹⁰⁰`, so that the digits of
  `E₀` are its first 100 decimal places.

Every minimizer arises from `X t` by an orthogonal transformation and a relabelling of the points,
so that its symmetry group and its convex hull arise from those of `X t` by the same orthogonal
transformation. -/
theorem thomson_30_points :
    ∃ t : Fin 14 → ℝ,
      (∀ k, t₀ k < t k ∧ t k < t₀ k + 1 / 10 ^ 100) ∧
      (∀ s, IsReferencePoint s ↔ s = t) ∧
      IsUniqueMinimizer (X t) ∧
      HasSymmetryGroupD2 (X t) ∧
      IsPolyhedron (X t) ∧
      E₀ < E (X t) ∧ E (X t) < E₀ + 1 / 10 ^ 100 := by
  obtain ⟨t, ht, huniq, -, -, hmin⟩ := T30.thomson30
  obtain ⟨hE, hunique⟩ := isUniqueMinimizer hmin relabel
  rw [← X_eq] at hE hunique
  refine ⟨t, fun k => ?_, fun s => ?_, hunique, ?_, ?_, ?_⟩
  · -- the decimals of the fourteen numbers
    rw [t₀_eq]
    exact T30.Shape.Digit.numbers ht k
  · -- the reference point exists and is unique
    rw [isReferencePoint_iff]
    exact ⟨huniq s, by rintro rfl; exact ht⟩
  · -- the symmetry group
    rw [X_eq]
    exact T30.Shape.symmetry_group ht
  · -- the polyhedron
    rw [X_eq]
    exact T30.Shape.polyhedron ht
  · -- the decimals of the energy
    rw [hE, E₀_eq]
    exact T30.Shape.Digit.energy ht

end Thomson30Points

end

/-- info: 'Thomson30Points.thomson_30_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson30Points.thomson_30_points
