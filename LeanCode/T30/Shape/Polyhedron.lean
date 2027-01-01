module
public import T30.Shape.Defs
public import T30.Signed30.OrbitValues
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# The polyhedron of the minimizer

This file proves that the convex hull of the thirty points has these points as vertices, the 84
edges of the list `edges` and, as faces, the 56 triangles of the list `triangles`
(`T30.Shape.polyhedron`).

1. The table `coord` contains the coordinates of the points, multiplied by `2 ^ 50` and rounded. The
   coordinates of the minimizer differ from it by at most `1` (`Signed30.Orbit.coord_close`).
2. The orientation of four points `i`, `j`, `k`, `l` is the determinant of the differences
   `j - i`, `k - i`, `l - i`. The integer `lower i j k l` is computed from the table and is a lower
   bound for it (`orient_pos`).
3. For each of the 56 triangles all other points lie on one side of its plane, so that it is a face.
   Every edge and every point is the intersection of two of the triangles, and the sum of two
   supporting functions belongs to the intersection of two faces.
4. If `i` and `j` do not form an edge, then `j - i` is a combination with positive coefficients of
   three linearly independent differences `p - i`, `q - i`, `r - i`; the coefficients are quotients
   of orientations. So no face contains `i` and `j`. Three points of which every two form an edge
   form one of the 56 triangles, and there are no four points of which every two form an edge. So
   there are no other faces.

The facts about the table and about the two lists are finite; the kernel evaluates them.
-/

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace T30.Shape

namespace Poly

/-! ## The table of the coordinates -/

/-- The coordinates of the thirty points, multiplied by `2 ^ 50` and rounded, as one natural number,
whose digits in base `2 ^ 52` are these integers plus `2 ^ 51`. -/
def packed : ℕ :=
  0xbc27a2e2d8b2370ddd374bb784703d7840a331243d85d1d274dd8f222c8b4487c703d7840a331243d85d1d274dd70ddd374bb7848fc287bf5cceebc27a2e2d8b238f222c8b4487c8fc287bf5ccee933ed43c67a085c9a2c7dcdb9cb1b9b1beaa4dc6cc12bc3985f8a365d38232464b1b9b1beaa4dc6cc12bc3985f85c9a2c7dcdb9c4e464e4155b24933ed43c67a08a365d382324644e464e4155b24a43328b7941cd4c35556ff530c75d76ce8b76f05bccd7486be33b3caaa900acf475d76ce8b76f05bccd7486be334c35556ff530c8a28931748910a43328b7941cdb3caaa900acf48a28931748910b346d29c43a6f9ef1b1e5ad9ab696f6ebaec1a24cb92d63bc591610e4e1a52655696f6ebaec1a24cb92d63bc5919ef1b1e5ad9ab9690914513e5eb346d29c43a6f610e4e1a526559690914513e5ea8ff3d759831b7e37a507a795d4ee3208d4dc2b5700c28a67ce581c85af8586a34ee3208d4dc2b5700c28a67ce57e37a507a795db11cdf72b23d5a8ff3d759831b81c85af8586a3b11cdf72b23d568fc0d9dbfbc1a6010e416e02851ef61321a9619703f2624043f59fef1be91fd851ef61321a9619703f2624043fa6010e416e028ae109ecde569f68fc0d9dbfbc159fef1be91fd8ae109ecde569f87a7a4868a747439bbc982c3a393c1395be28da78585b79758b9bc644367d3c5d93c1395be28da78585b79758b9439bbc982c3a36c3ec6a41d72687a7a4868a747bc644367d3c5d6c3ec6a41d72680000000000008000000000000400000000000080000000000008000000000000c000000000000

/-- The coordinate `k` of the point `i`, multiplied by `2 ^ 50` and rounded. -/
def coord (i : Fin 30) (k : Fin 3) : ℤ :=
  ((packed / 2 ^ (52 * (3 * i.val + k.val)) % 2 ^ 52 : ℕ) : ℤ) - 2 ^ 51

/-! ## Orientations -/

/-- The determinant of the matrix with the rows `(x₀, x₁, x₂)`, `(y₀, y₁, y₂)`, `(z₀, z₁, z₂)`. -/
def det (x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : ℝ) : ℝ :=
  x₀ * y₁ * z₂ + x₁ * y₂ * z₀ + x₂ * y₀ * z₁ +
    -x₀ * y₂ * z₁ + -x₁ * y₀ * z₂ + -x₂ * y₁ * z₀

/-- The orientation of the points `i`, `j`, `k`, `l` of `P`. -/
def orient (P : Fin 30 → Point) (i j k l : Fin 30) : ℝ :=
  det (P j 0 - P i 0) (P j 1 - P i 1) (P j 2 - P i 2) (P k 0 - P i 0) (P k 1 - P i 1)
    (P k 2 - P i 2) (P l 0 - P i 0) (P l 1 - P i 1) (P l 2 - P i 2)

/-- A lower bound for a product of three real numbers that differ from the integers `x`, `y`, `z` by
at most `2`. -/
def lowerProd (x y z : ℤ) : ℤ :=
  x * y * z - ((x.natAbs + 2) * (y.natAbs + 2) * (z.natAbs + 2) - x.natAbs * y.natAbs * z.natAbs)

/-- A lower bound for the determinant of a real matrix whose entries differ from the given integers
by at most `2`. -/
def lowerDet (x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : ℤ) : ℤ :=
  lowerProd x₀ y₁ z₂ + lowerProd x₁ y₂ z₀ + lowerProd x₂ y₀ z₁ +
    lowerProd (-x₀) y₂ z₁ + lowerProd (-x₁) y₀ z₂ + lowerProd (-x₂) y₁ z₀

/-- A lower bound for `2 ^ 150` times the orientation of the points `i`, `j`, `k`, `l`, from the
table. -/
def lower (i j k l : Fin 30) : ℤ :=
  lowerDet (coord j 0 - coord i 0) (coord j 1 - coord i 1) (coord j 2 - coord i 2)
    (coord k 0 - coord i 0) (coord k 1 - coord i 1) (coord k 2 - coord i 2)
    (coord l 0 - coord i 0) (coord l 1 - coord i 1) (coord l 2 - coord i 2)

theorem lowerProd_le {u v w : ℝ} {x y z : ℤ} (hu : |u - x| ≤ 2) (hv : |v - y| ≤ 2)
    (hw : |w - z| ≤ 2) : (lowerProd x y z : ℝ) ≤ u * v * w := by
  have v1 : |v| ≤ |(y : ℝ)| + 2 := by linarith [abs_sub_abs_le_abs_sub v y]
  have w1 : |w| ≤ |(z : ℝ)| + 2 := by linarith [abs_sub_abs_le_abs_sub w z]
  have key : |u * v * w - x * y * z| ≤ (|(x : ℝ)| + 2) * (|(y : ℝ)| + 2) * (|(z : ℝ)| + 2) -
      |(x : ℝ)| * |(y : ℝ)| * |(z : ℝ)| := by
    calc |u * v * w - x * y * z|
        = |(u - x) * v * w + x * (v - y) * w + x * y * (w - z)| := by congr 1; ring
      _ ≤ |(u - x) * v * w| + |x * (v - y) * w| + |x * y * (w - z)| := abs_add_three _ _ _
      _ = |u - x| * |v| * |w| + |(x : ℝ)| * |v - y| * |w| + |(x : ℝ)| * |(y : ℝ)| * |w - z| := by
        simp only [abs_mul]
      _ ≤ 2 * (|(y : ℝ)| + 2) * (|(z : ℝ)| + 2) + |(x : ℝ)| * 2 * (|(z : ℝ)| + 2) +
          |(x : ℝ)| * |(y : ℝ)| * 2 := by gcongr
      _ = _ := by ring
  have h := (abs_le.1 key).1
  simp only [lowerProd, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    Nat.cast_natAbs, Int.cast_abs, Int.cast_id]
  linarith

/-- If the lower bound from the table is positive, then the orientation is positive. -/
theorem orient_pos {P : Fin 30 → Point} (hP : ∀ i k, |2 ^ 50 * P i k - coord i k| ≤ 1) {i j k l : Fin 30}
    (h : 0 < lower i j k l) : 0 < orient P i j k l := by
  have e : ∀ p m, |(2 ^ 50 * P p m - 2 ^ 50 * P i m) - ((coord p m - coord i m : ℤ) : ℝ)| ≤ 2 := by
    intro p m
    have h1 := abs_le.1 (hP p m)
    have h2 := abs_le.1 (hP i m)
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith
  have e' : ∀ p m, |-(2 ^ 50 * P p m - 2 ^ 50 * P i m) - ((-(coord p m - coord i m) : ℤ) : ℝ)| ≤ 2 := by
    intro p m
    rw [Int.cast_neg, ← neg_sub', abs_neg]
    exact e p m
  have h0 : (0 : ℝ) < lower i j k l := by exact_mod_cast h
  have t1 := lowerProd_le (e j 0) (e k 1) (e l 2)
  have t2 := lowerProd_le (e j 1) (e k 2) (e l 0)
  have t3 := lowerProd_le (e j 2) (e k 0) (e l 1)
  have t4 := lowerProd_le (e' j 0) (e k 2) (e l 1)
  have t5 := lowerProd_le (e' j 1) (e k 0) (e l 2)
  have t6 := lowerProd_le (e' j 2) (e k 1) (e l 0)
  simp only [lower, lowerDet] at h0
  push_cast only [Int.cast_add] at h0
  have h1 : 0 < (2 ^ 50) ^ 3 * orient P i j k l := by
    refine h0.trans_le ?_
    rw [orient, det]
    linarith
  exact (mul_pos_iff_of_pos_left (by norm_num)).1 h1

/-! ## Faces of a general family of 30 points -/

theorem inner_eq (u p : Point) : inner ℝ u p = u 0 * p 0 + u 1 * p 1 + u 2 * p 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- The normal vector `(P k - P i) × (P j - P i)` of the plane of the points `i`, `j`, `k`. -/
def normal (P : Fin 30 → Point) (i j k : Fin 30) : Point :=
  !₂[(P k 1 - P i 1) * (P j 2 - P i 2) - (P k 2 - P i 2) * (P j 1 - P i 1),
    (P k 2 - P i 2) * (P j 0 - P i 0) - (P k 0 - P i 0) * (P j 2 - P i 2),
    (P k 0 - P i 0) * (P j 1 - P i 1) - (P k 1 - P i 1) * (P j 0 - P i 0)]

theorem inner_normal (P : Fin 30 → Point) (i j k l : Fin 30) :
    inner ℝ (normal P i j k) (P l) = inner ℝ (normal P i j k) (P i) - orient P i j k l := by
  rw [inner_eq, inner_eq, orient, det]
  simp only [normal, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- If all other points lie on the positive side of the plane of `i`, `j`, `k`, then `i`, `j`, `k`
form a face. -/
theorem isFace_of_orient {P : Fin 30 → Point} {i j k : Fin 30}
    (h : ∀ l, l = i ∨ l = j ∨ l = k ∨ 0 < orient P i j k l) (ho : ∃ l, 0 < orient P i j k l) :
    IsFace P {i, j, k} := by
  have z1 : orient P i j k i = 0 := by rw [orient, det]; ring
  have z2 : orient P i j k j = 0 := by rw [orient, det]; ring
  have z3 : orient P i j k k = 0 := by rw [orient, det]; ring
  refine ⟨⟨i, by simp⟩, normal P i j k, inner ℝ (normal P i j k) (P i), ?_, fun l => ?_⟩
  · intro hu
    obtain ⟨l, hl⟩ := ho
    have e := inner_normal P i j k l
    rw [hu, inner_zero_left, inner_zero_left] at e
    linarith
  · rw [inner_normal P i j k l]
    have hm : l ∈ ({i, j, k} : Set (Fin 30)) ↔ l = i ∨ l = j ∨ l = k := by simp
    rw [hm]
    rcases h l with rfl | rfl | rfl | hl
    · simp [z1]
    · simp [z2]
    · simp [z3]
    · refine ⟨by linarith, iff_of_false (by linarith) ?_⟩
      rintro (rfl | rfl | rfl) <;> linarith

/-- The intersection of two faces, if it is not empty, is a face: the sum of two supporting
functions supports it. -/
theorem isFace_inter {P : Fin 30 → Point} {S T : Set (Fin 30)} (hS : IsFace P S) (hT : IsFace P T)
    (hne : (S ∩ T).Nonempty) (hu : ∃ i, i ∉ S) : IsFace P (S ∩ T) := by
  obtain ⟨-, u, c, -, h⟩ := hS
  obtain ⟨-, v, d, -, h'⟩ := hT
  refine ⟨hne, u + v, c + d, ?_, fun i => ?_⟩
  · intro h0
    obtain ⟨m, hm, hm'⟩ := hne
    obtain ⟨i, hi⟩ := hu
    have e : ∀ l, inner ℝ u (P l) + inner ℝ v (P l) = 0 := fun l => by
      rw [← inner_add_left, h0, inner_zero_left]
    have e1 := e m
    rw [(h m).2.2 hm, (h' m).2.2 hm'] at e1
    exact hi ((h i).2.1 (le_antisymm (h i).1 (by linarith [e i, (h' i).1])))
  · rw [inner_add_left, Set.mem_inter_iff, ← (h i).2, ← (h' i).2]
    have h1 := (h i).1
    have h2 := (h' i).1
    exact ⟨by linarith, fun e => ⟨by linarith, by linarith⟩, fun e => by rw [e.1, e.2]⟩

/-- If `j - i` is a combination with positive coefficients of the three linearly independent
differences `p - i`, `q - i`, `r - i`, then no face contains `i` and `j`. -/
theorem not_mem_of_orient {P : Fin 30 → Point} {i j p q r : Fin 30} (h0 : 0 < orient P i p q r)
    (h1 : 0 < orient P i j q r) (h2 : 0 < orient P i p j r) (h3 : 0 < orient P i p q j)
    {S : Set (Fin 30)} (hS : IsFace P S) (hi : i ∈ S) (hj : j ∈ S) : False := by
  obtain ⟨-, u, c, hu, h⟩ := hS
  have ei := (h i).2.2 hi
  have ej := (h j).2.2 hj
  have up := (h p).1
  have uq := (h q).1
  have ur := (h r).1
  rw [← ei] at ej up uq ur
  rw [inner_eq, inner_eq] at ej up uq ur
  -- Cramer's rule
  have cr : orient P i j q r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P p 0 + u 1 * P p 1 + u 2 * P p 2)) +
      orient P i p j r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P q 0 + u 1 * P q 1 + u 2 * P q 2)) +
      orient P i p q j * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P r 0 + u 1 * P r 1 + u 2 * P r 2)) = 0 := by
    have e : orient P i p q r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P j 0 + u 1 * P j 1 + u 2 * P j 2)) = 0 := by rw [ej]; ring
    rw [← e]
    simp only [orient, det]
    ring
  have t1 := mul_nonneg h1.le (sub_nonneg.2 up)
  have t2 := mul_nonneg h2.le (sub_nonneg.2 uq)
  have t3 := mul_nonneg h3.le (sub_nonneg.2 ur)
  rw [add_eq_zero_iff_of_nonneg (add_nonneg t1 t2) t3, add_eq_zero_iff_of_nonneg t1 t2] at cr
  have z1 := (mul_eq_zero.1 cr.1.1).resolve_left h1.ne'
  have z2 := (mul_eq_zero.1 cr.1.2).resolve_left h2.ne'
  have z3 := (mul_eq_zero.1 cr.2).resolve_left h3.ne'
  -- the vector `u` is orthogonal to three linearly independent vectors
  refine hu ?_
  have k0 : orient P i p q r * u 0 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 1 - P i 1) * (P r 2 - P i 2) - (P q 2 - P i 2) * (P r 1 - P i 1)) * z1
      - ((P r 1 - P i 1) * (P p 2 - P i 2) - (P r 2 - P i 2) * (P p 1 - P i 1)) * z2
      - ((P p 1 - P i 1) * (P q 2 - P i 2) - (P p 2 - P i 2) * (P q 1 - P i 1)) * z3
  have k1 : orient P i p q r * u 1 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 2 - P i 2) * (P r 0 - P i 0) - (P q 0 - P i 0) * (P r 2 - P i 2)) * z1
      - ((P r 2 - P i 2) * (P p 0 - P i 0) - (P r 0 - P i 0) * (P p 2 - P i 2)) * z2
      - ((P p 2 - P i 2) * (P q 0 - P i 0) - (P p 0 - P i 0) * (P q 2 - P i 2)) * z3
  have k2 : orient P i p q r * u 2 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 0 - P i 0) * (P r 1 - P i 1) - (P q 1 - P i 1) * (P r 0 - P i 0)) * z1
      - ((P r 0 - P i 0) * (P p 1 - P i 1) - (P r 1 - P i 1) * (P p 0 - P i 0)) * z2
      - ((P p 0 - P i 0) * (P q 1 - P i 1) - (P p 1 - P i 1) * (P q 0 - P i 0)) * z3
  ext m
  fin_cases m
  · exact (mul_eq_zero.1 k0).resolve_left h0.ne'
  · exact (mul_eq_zero.1 k1).resolve_left h0.ne'
  · exact (mul_eq_zero.1 k2).resolve_left h0.ne'

/-! ## The finite facts about the table and the lists

The lists `edges` and `triangles` are coded by natural numbers, so that the kernel finds out quickly
whether a pair or a triple belongs to them. -/

/-- The number with the binary digit `1` at the places in the list `w`. -/
def bits (w : List ℕ) : ℕ := w.foldr (fun j m => 2 ^ j ||| m) 0

theorem testBit_bits (w : List ℕ) (j : ℕ) : (bits w).testBit j = true ↔ j ∈ w := by
  induction w with
  | nil => simp [bits]
  | cons i w ih =>
    change (2 ^ i ||| bits w).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_iff,
      List.mem_cons, eq_comm]

/-- The list `edges` as a number: the pair `(i, j)` has the place `30 i + j`. -/
def edgeBits : ℕ := bits (edges.map fun e => 30 * e.1.val + e.2.val)

/-- The list `triangles` as a number: the triple `(i, j, k)` has the place `900 i + 30 j + k`. -/
def triangleBits : ℕ := bits (triangles.map fun t => 900 * t.1.val + 30 * t.2.1.val + t.2.2.val)

/-- The pair `(i, j)` belongs to the list `edges`. -/
def isEdge (i j : Fin 30) : Bool := edgeBits.testBit (30 * i.val + j.val)

/-- The triple `(i, j, k)` belongs to the list `triangles`. -/
def isTriangle (i j k : Fin 30) : Bool :=
  triangleBits.testBit (900 * i.val + 30 * j.val + k.val)

theorem isEdge_iff (i j : Fin 30) : isEdge i j = true ↔ (i, j) ∈ edges := by
  rw [isEdge, edgeBits, testBit_bits, List.mem_map]
  constructor
  · rintro ⟨⟨p, q⟩, h, e⟩
    have e' : 30 * p.val + q.val = 30 * i.val + j.val := e
    obtain rfl : p = i := Fin.ext (by omega)
    obtain rfl : q = j := Fin.ext (by omega)
    exact h
  · exact fun h => ⟨_, h, rfl⟩

theorem isTriangle_iff (i j k : Fin 30) : isTriangle i j k = true ↔ (i, j, k) ∈ triangles := by
  rw [isTriangle, triangleBits, testBit_bits, List.mem_map]
  constructor
  · rintro ⟨⟨p, q, r⟩, h, e⟩
    have e' : 900 * p.val + 30 * q.val + r.val = 900 * i.val + 30 * j.val + k.val := e
    obtain rfl : p = i := Fin.ext (by omega)
    obtain rfl : q = j := Fin.ext (by omega)
    obtain rfl : r = k := Fin.ext (by omega)
    exact h
  · exact fun h => ⟨_, h, rfl⟩

/-- The three corners of the triangle `t` as a number. -/
def corners (t : Fin 30 × Fin 30 × Fin 30) : ℕ := bits [t.1.val, t.2.1.val, t.2.2.val]

theorem mem_corners (t : Fin 30 × Fin 30 × Fin 30) (l : Fin 30) :
    (corners t).testBit l.val = true ↔ l = t.1 ∨ l = t.2.1 ∨ l = t.2.2 := by
  rw [corners, testBit_bits]
  simp [Fin.ext_iff]

/-- The integer `z` is positive. -/
def isPositive : ℤ → Bool
  | .ofNat n => Nat.blt 0 n
  | .negSucc _ => false

theorem isPositive_iff (z : ℤ) : isPositive z = true ↔ 0 < z := by
  cases z with
  | ofNat n => simp [isPositive]
  | negSucc n => simp [isPositive]

/-- The labels `0, …, 29`. -/
def labels : List (Fin 30) := List.finRange 30

/-- For each of the 56 triangles all other points lie on one side of its plane. -/
theorem triangle_side : ∀ t ∈ triangles,
    (∀ l : Fin 30, (corners t).testBit l = true ∨ 0 < lower t.1 t.2.1 t.2.2 l) ∨
      (∀ l : Fin 30, (corners t).testBit l = true ∨ 0 < lower t.1 t.2.2 t.2.1 l) := by
  have h : (triangles.all fun t =>
      (labels.all fun l => (corners t).testBit l || isPositive (lower t.1 t.2.1 t.2.2 l)) ||
        labels.all fun l => (corners t).testBit l || isPositive (lower t.1 t.2.2 t.2.1 l)) =
      true := by
    decide +kernel
  simpa only [List.all_eq_true, Bool.or_eq_true, isPositive_iff, labels, List.mem_finRange,
    true_imp_iff] using h

/-- Every triangle leaves out one of the points. -/
theorem triangle_other : ∀ t ∈ triangles, ∃ l : Fin 30, (corners t).testBit l = false := by
  have h : (triangles.all fun t => labels.any fun l => !(corners t).testBit l) = true := by
    decide +kernel
  simpa only [List.all_eq_true, List.any_eq_true, Bool.not_eq_true', labels, List.mem_finRange,
    true_and] using h

/-- Every edge is the intersection of two of the triangles. -/
theorem edge_inter : ∀ e ∈ edges, ∃ s ∈ triangles, ∃ t ∈ triangles,
    corners s &&& corners t = bits [e.1.val, e.2.val] := by
  have h : (edges.all fun e => triangles.any fun s =>
      Nat.beq (corners s &&& bits [e.1.val, e.2.val]) (bits [e.1.val, e.2.val]) &&
        triangles.any fun t => Nat.beq (corners s &&& corners t) (bits [e.1.val, e.2.val])) =
      true := by
    decide +kernel
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  intro e he
  obtain ⟨s, hs, -, t, ht, h1⟩ := h e he
  exact ⟨s, hs, t, ht, h1⟩

/-- Every point is the intersection of two of the triangles. -/
theorem vertex_inter : ∀ i : Fin 30, ∃ s ∈ triangles, ∃ t ∈ triangles,
    corners s &&& corners t = bits [i.val] := by
  have h : (labels.all fun i => triangles.any fun s => triangles.any fun t =>
      Nat.beq (corners s &&& corners t) (bits [i.val])) = true := by
    decide +kernel
  simpa only [List.all_eq_true, List.any_eq_true, Nat.beq_eq, labels, List.mem_finRange,
    true_imp_iff] using h

/-- The points that form an edge with the point `i`, in their cyclic order around `i`. -/
def neighbours : Fin 30 → List (Fin 30) :=
  ![[6, 11, 24, 7, 10, 25], [8, 13, 22, 9, 12, 23], [4, 18, 17, 22, 9, 20], [5, 19, 16, 23, 8, 21],
     [2, 18, 7, 24, 15, 20], [3, 19, 6, 25, 14, 21], [0, 11, 27, 19, 5, 25], [0, 10, 26, 18, 4, 24],
     [1, 13, 29, 21, 3, 23], [1, 12, 28, 20, 2, 22], [0, 7, 26, 14, 25], [0, 6, 27, 15, 24],
     [1, 9, 28, 16, 23], [1, 8, 29, 17, 22], [5, 21, 29, 26, 10, 25], [4, 20, 28, 27, 11, 24],
     [3, 19, 27, 28, 12, 23], [2, 18, 26, 29, 13, 22], [2, 4, 7, 26, 17], [3, 5, 6, 27, 16],
     [2, 4, 15, 28, 9], [3, 5, 14, 29, 8], [1, 9, 2, 17, 13], [1, 8, 3, 16, 12], [0, 7, 4, 15, 11],
     [0, 6, 5, 14, 10], [7, 10, 14, 29, 17, 18], [6, 11, 15, 28, 16, 19], [9, 12, 16, 27, 15, 20],
     [8, 13, 17, 26, 14, 21]]

/-- If `i < j` do not form an edge, then `j - i` is a combination with positive coefficients of the
differences `p - i`, `q - i`, `r - i` for three neighbours `p`, `q`, `r` of `i`. -/
theorem not_edge : ∀ i j : Fin 30, i < j → isEdge i j = true ∨ ∃ p q r, 0 < lower i p q r ∧
    0 < lower i j q r ∧ 0 < lower i p j r ∧ 0 < lower i p q j := by
  have h : (labels.all fun i => labels.all fun j => !Nat.blt i j || (isEdge i j ||
      (neighbours i).any fun p => (neighbours i).any fun q => isPositive (lower i p q j) &&
        (neighbours i).any fun r => isPositive (lower i j q r) && (isPositive (lower i p j r) &&
          isPositive (lower i p q r)))) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    isPositive_iff, labels, List.mem_finRange, true_imp_iff] at h
  intro i j hij
  rcases h i j with h | h | ⟨p, -, q, -, h3, r, -, h1, h2, h0⟩
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq] at h
    exact absurd hij h
  · exact Or.inl h
  · exact Or.inr ⟨p, q, r, h0, h1, h2, h3⟩

/-- Three points of which every two form an edge form one of the triangles. -/
theorem three_edges : ∀ e ∈ edges, ∀ k, isEdge e.1 k = true → isEdge e.2 k = true →
    isTriangle e.1 e.2 k = true := by
  have h : (edges.all fun e => labels.all fun k =>
      !(isEdge e.1 k && isEdge e.2 k) || isTriangle e.1 e.2 k) = true := by
    decide +kernel
  intro e he k h1 h2
  simpa [h1, h2] using List.all_eq_true.1 (List.all_eq_true.1 h e he) k (List.mem_finRange k)

/-- There are no four points of which every two form an edge. -/
theorem four_edges : ∀ t ∈ triangles, ∀ l, isEdge t.1 l = true → isEdge t.2.1 l = true →
    isEdge t.2.2 l = false := by
  have h : (triangles.all fun t => labels.all fun l =>
      !(isEdge t.1 l && (isEdge t.2.1 l && isEdge t.2.2 l))) = true := by
    decide +kernel
  intro t ht l h1 h2
  simpa [h1, h2] using List.all_eq_true.1 (List.all_eq_true.1 h t ht) l (List.mem_finRange l)

end Poly

open Poly in
/-- **The polyhedron of a family close to the table.** If the coordinates of `P`, multiplied by
`2 ^ 50`, differ from the table by at most `1`, then the faces of the convex hull of `P` are the 30
points, the 84 edges and the 56 triangles of the lists, and no other sets. -/
theorem polyhedron_of_near {P : Fin 30 → Point} (hP : ∀ i k, |2 ^ 50 * P i k - coord i k| ≤ 1) :
    IsPolyhedron P := by
  -- the 56 triangles are faces
  have tri : ∀ t ∈ triangles, IsFace P {t.1, t.2.1, t.2.2} := by
    intro t ht
    obtain ⟨l, hl⟩ := triangle_other t ht
    rcases triangle_side t ht with h | h
    · refine isFace_of_orient (fun l => ?_) ⟨l, orient_pos hP ((h l).resolve_left (by simp [hl]))⟩
      rcases h l with h' | h'
      · rw [mem_corners] at h'
        tauto
      · exact Or.inr (Or.inr (Or.inr (orient_pos hP h')))
    · rw [show ({t.1, t.2.1, t.2.2} : Set (Fin 30)) = {t.1, t.2.2, t.2.1} by rw [Set.pair_comm]]
      refine isFace_of_orient (fun l => ?_) ⟨l, orient_pos hP ((h l).resolve_left (by simp [hl]))⟩
      rcases h l with h' | h'
      · rw [mem_corners] at h'
        tauto
      · exact Or.inr (Or.inr (Or.inr (orient_pos hP h')))
  -- so are the nonempty intersections of two of them
  have inter : ∀ s ∈ triangles, ∀ t ∈ triangles, ∀ w : List ℕ,
      corners s &&& corners t = bits w → ∀ S : Set (Fin 30), S.Nonempty →
      (∀ l : Fin 30, l ∈ S ↔ l.val ∈ w) → IsFace P S := by
    intro s hs t ht w h S hne hS
    have e : S = {s.1, s.2.1, s.2.2} ∩ {t.1, t.2.1, t.2.2} := by
      ext l
      rw [hS l, ← testBit_bits, ← h, Nat.testBit_and, Bool.and_eq_true, mem_corners, mem_corners]
      simp
    obtain ⟨l, hl⟩ := triangle_other s hs
    rw [e] at hne ⊢
    refine isFace_inter (tri s hs) (tri t ht) hne ⟨l, fun hl' => ?_⟩
    rw [(mem_corners s l).2 (by simpa using hl')] at hl
    exact absurd hl (by simp)
  intro S
  constructor
  · intro hS
    -- two points of a face form an edge
    have adj : ∀ i ∈ S, ∀ j ∈ S, i < j → (i, j) ∈ edges := by
      intro i hi j hj hij
      rcases not_edge i j hij with h | ⟨p, q, r, h0, h1, h2, h3⟩
      · exact (isEdge_iff i j).1 h
      · exact (not_mem_of_orient (orient_pos hP h0) (orient_pos hP h1) (orient_pos hP h2)
          (orient_pos hP h3) hS hi hj).elim
    -- the labels of the face in increasing order
    classical
    obtain ⟨w, hw, hs⟩ : ∃ w : List (Fin 30), w.Pairwise (· < ·) ∧ ∀ l, l ∈ S ↔ l ∈ w :=
      ⟨(List.finRange 30).filter (· ∈ S), (List.pairwise_lt_finRange 30).filter _, by simp⟩
    match w, hw, hs with
    | [], _, hs =>
      obtain ⟨i, hi⟩ := hS.1
      simpa using (hs i).1 hi
    | [i], _, hs => exact Or.inl ⟨i, by ext l; rw [hs]; simp⟩
    | [i, j], hw, hs =>
      have h1 : i < j := by simpa using hw
      exact Or.inr (Or.inl ⟨i, j, adj i ((hs i).2 (by simp)) j ((hs j).2 (by simp)) h1,
        by ext l; rw [hs]; simp⟩)
    | [i, j, k], hw, hs =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true] at hw
      have mi := (hs i).2 (by simp)
      have mj := (hs j).2 (by simp)
      have mk := (hs k).2 (by simp)
      have ht := three_edges (i, j) (adj i mi j mj hw.1.1) k
        ((isEdge_iff i k).2 (adj i mi k mk hw.1.2)) ((isEdge_iff j k).2 (adj j mj k mk hw.2))
      exact Or.inr (Or.inr ⟨i, j, k, (isTriangle_iff i j k).1 ht, by ext l; rw [hs]; simp⟩)
    | i :: j :: k :: m :: w, hw, hs =>
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hw
      have mi := (hs i).2 (by simp)
      have mj := (hs j).2 (by simp)
      have mk := (hs k).2 (by simp)
      have mm := (hs m).2 (by simp)
      have ht := three_edges (i, j) (adj i mi j mj hw.1.1) k
        ((isEdge_iff i k).2 (adj i mi k mk hw.1.2.1)) ((isEdge_iff j k).2 (adj j mj k mk hw.2.1.1))
      have hf := four_edges (i, j, k) ((isTriangle_iff i j k).1 ht) m
        ((isEdge_iff i m).2 (adj i mi m mm hw.1.2.2.1))
        ((isEdge_iff j m).2 (adj j mj m mm hw.2.1.2.1))
      exact absurd ((isEdge_iff k m).2 (adj k mk m mm hw.2.2.1.1)) (by simp [hf])
  · rintro (⟨i, rfl⟩ | ⟨i, j, h, rfl⟩ | ⟨i, j, k, h, rfl⟩)
    · obtain ⟨s, hs, t, ht, h⟩ := vertex_inter i
      exact inter s hs t ht _ h _ ⟨i, rfl⟩ (by simp [Fin.ext_iff])
    · obtain ⟨s, hs, t, ht, h⟩ := edge_inter (i, j) h
      exact inter s hs t ht _ h _ ⟨i, by simp⟩ (by simp [Fin.ext_iff])
    · exact tri (i, j, k) h

open Poly in
/-- The table contains the coordinates of the proof, in the order of `Showcase.lean`. -/
theorem coord_order : ∀ i k, coord i k = Signed30.Orbit.coord (order i) k := by
  decide +kernel

/-- **The polyhedron.** The faces of the convex hull of the minimizer are the 30 points, the 84 edges
and the 56 triangles of the lists, and no other sets. -/
theorem polyhedron {d : Thomson30.Parameters} (hd : Thomson30.IsReference d) :
    IsPolyhedron (Thomson30.X d ∘ order) :=
  polyhedron_of_near fun i k => by
    rw [coord_order]
    exact (Signed30.Orbit.coord_close hd (order i) k).le

end T30.Shape
end
end
