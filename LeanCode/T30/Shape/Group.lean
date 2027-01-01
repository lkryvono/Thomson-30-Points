module
public import T30.Shape.Defs
public import T30.Signed30.OrbitExact

/-!
# The symmetry group of the minimizer

`T30.Shape.symmetry_group`: the orthogonal transformations that map the set of the thirty points onto
itself are the identity and the rotations by `π` about the three coordinate axes. By
`Signed30.Orbit.symmetry_of_isometry` such a transformation permutes the points as one of the four
displayed maps; the two linear maps agree on the points of one orbit of four points, whose sums are
multiples of the three unit vectors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace T30.Shape
open Thomson30 Signed30.Orbit
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem order_bijective : Function.Bijective order := by
  rw [← Finite.injective_iff_bijective]
  decide +kernel

theorem range_order (Z : Fin 30 → Point) : Set.range (Z ∘ order) = Set.range Z :=
  order_bijective.2.range_comp Z

/-- The displayed signs as a linear map. -/
def signs (g : Fin 4) : Point →ₗ[ℝ] Point where
  toFun v := WithLp.toLp 2 fun k => R.sg g k * v k
  map_add' v w := by ext k; simp [mul_add]
  map_smul' c v := by ext k; simp [mul_left_comm]

theorem axes_id : ∀ g k, axes g k = k := by decide +kernel

theorem signs_point (d : Parameters) (g : Fin 4) (i : Fin 30) :
    signs g (Thomson30.X d i) = Thomson30.X d (perm g i) := by
  ext k
  rw [R.x_perm d g i k, axes_id]
  rfl

theorem signs_eq (g : Fin 4) : ⇑(signs g) = id ∨ ∃ k, ⇑(signs g) = halfTurn k := by
  have h : ∀ g : Fin 4, ∀ k, sign g k = (![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] : Fin 4 → Fin 3 → ℤ) g k := by
    decide +kernel
  have e (v : Point) (k : Fin 3) : signs g v k = (sign g k : ℝ) * v k := rfl
  fin_cases g
  · refine .inl (funext fun v => ?_)
    ext k
    rw [e, h]
    fin_cases k <;> simp
  · refine .inr ⟨0, funext fun v => ?_⟩
    ext k
    rw [e, h]
    fin_cases k <;> simp [halfTurn]
  · refine .inr ⟨1, funext fun v => ?_⟩
    ext k
    rw [e, h]
    fin_cases k <;> simp [halfTurn]
  · refine .inr ⟨2, funext fun v => ?_⟩
    ext k
    rw [e, h]
    fin_cases k <;> simp [halfTurn]

/-- The sum of the first point and of its image under the half-turn about the axis `k`. -/
theorem axis_sum (d : Parameters) (k : Fin 3) :
    Thomson30.X d 0 + Thomson30.X d (perm k.succ 0) =
      (2 * Thomson30.X d 0 k) • EuclideanSpace.single k (1 : ℝ) := by
  have h : ∀ g : Fin 4, ∀ k, sign g k = (![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] : Fin 4 → Fin 3 → ℤ) g k := by
    decide +kernel
  ext l
  have e := R.x_perm d k.succ 0 l
  rw [axes_id, R.sg, h] at e
  change Thomson30.X d 0 l + Thomson30.X d (perm k.succ 0) l = _
  rw [e]
  fin_cases k <;> fin_cases l <;> simp <;> ring

theorem coordinate_ne {d : Parameters} (hd : IsReference d) (k : Fin 3) : Thomson30.X d 0 k ≠ 0 := by
  intro h
  have e := coord_close hd 0 k
  rw [h, mul_zero, zero_sub, abs_neg] at e
  have big : ∀ k : Fin 3, 1 < |coord 0 k| := by decide +kernel
  have e' : |coord 0 k| < 1 := by
    rw [← Int.cast_lt (R := ℝ), Int.cast_abs]
    simpa using e
  exact absurd (big k) (not_lt.mpr e'.le)

/-- Two linear maps that agree on the four points of the first orbit are equal. -/
theorem eq_of_points {d : Parameters} (hd : IsReference d) {f g : Point →ₗ[ℝ] Point}
    (h : ∀ i, f (Thomson30.X d i) = g (Thomson30.X d i)) : f = g := by
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro k
  have e : f ((2 * Thomson30.X d 0 k) • EuclideanSpace.single k (1 : ℝ)) =
      g ((2 * Thomson30.X d 0 k) • EuclideanSpace.single k (1 : ℝ)) := by
    rw [← axis_sum, map_add, map_add, h, h]
  rw [map_smul, map_smul] at e
  simpa using smul_right_injective Point (mul_ne_zero two_ne_zero (coordinate_ne hd k)) e

/-- **The symmetry group** of the minimizer consists of the identity and of the three half-turns. -/
theorem symmetry_group {d : Parameters} (hd : IsReference d) :
    HasSymmetryGroupD2 (Thomson30.X d ∘ order) := by
  constructor
  · intro k
    have e : halfTurn k = signs k.succ := by
      have h := signs_eq k.succ
      have hs : ∀ g : Fin 4, ∀ k, sign g k = (![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] : Fin 4 → Fin 3 → ℤ) g k := by
        decide +kernel
      funext v
      ext l
      change _ = (sign k.succ l : ℝ) * v l
      rw [hs]
      fin_cases k <;> fin_cases l <;> simp [halfTurn]
    rw [IsSymmetry, range_order, e, ← Set.range_comp]
    have p : ⇑(signs k.succ) ∘ Thomson30.X d = Thomson30.X d ∘ perm k.succ :=
      funext fun i => signs_point d k.succ i
    have hb : Function.Injective (perm k.succ) := fun _ _ => R.label_perm k.succ _ _
    rw [p, (Finite.injective_iff_bijective.mp hb).2.range_comp]
  · intro U hU
    rw [IsSymmetry, range_order] at hU
    have h (i : Fin 30) : ∃ j, Thomson30.X d j = U (Thomson30.X d i) := by
      have m : U (Thomson30.X d i) ∈ Set.range (Thomson30.X d) := by
        rw [← hU]
        exact ⟨_, ⟨i, rfl⟩, rfl⟩
      exact m
    choose σ hσ using h
    obtain ⟨g, hg⟩ := symmetry_of_isometry hd σ U hσ
    have e : U.toLinearEquiv.toLinearMap = signs g := by
      apply eq_of_points hd
      intro i
      rw [signs_point, ← hg]
      exact (hσ i).symm
    have e' : ⇑U = ⇑(signs g) := funext fun v => LinearMap.congr_fun e v
    rw [e']
    exact signs_eq g

end T30.Shape
end
end
