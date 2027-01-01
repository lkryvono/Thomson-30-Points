module
public import T30.Net.Basic

@[expose] public section

/-! The nearest copy exists, and `Y` turned to it is aligned. -/
noncomputable section
namespace Net
open Finset Matrix T30.Ball
open scoped RealInnerProductSpace
set_option Elab.async false
set_option maxHeartbeats 1000000
variable {n : ℕ} {ι : Type}

/-! ### Orthogonal maps and matrices -/

theorem dot_inner (x y : V) : ∑ k, x k * y k = ⟪x, y⟫ := by
  simp [PiLp.inner_apply, mul_comm]

theorem orth_inner {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) (x y : V) :
    ⟪(toLpLin 2 2 U) x, (toLpLin 2 2 U) y⟫ = ⟪x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, star_trivial, dotProduct_mulVec,
    ← mulVec_transpose, mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).mp hU, one_mulVec]

/-- The isometry of an orthogonal matrix. -/
def ofOrth {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) : V ≃ₗᵢ[ℝ] V :=
  let f := (toLpLin 2 2 U).isometryOfInner (orth_inner hU)
  LinearIsometryEquiv.ofSurjective f
    (fun y => ⟨(toLpLin 2 2 Uᵀ) y, show (toLpLin 2 2 U) _ = y from by
       simp only [toLpLin_apply, mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp hU, one_mulVec, WithLp.toLp_ofLp]⟩)

theorem ofOrth_apply {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) (x : V) (k : Fin 3) :
    ofOrth hU x k = ∑ m, U k m * x m := rfl

/-- The matrix of an isometry. -/
def mat (Q : V ≃ₗᵢ[ℝ] V) : Matrix (Fin 3) (Fin 3) ℝ := fun k m => Q (EuclideanSpace.single m 1) k

theorem mat_mem (Q : V ≃ₗᵢ[ℝ] V) : mat Q ∈ orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_iff']
  ext l m
  rw [mul_apply, one_apply]
  have h := dot_inner (Q (EuclideanSpace.single l 1)) (Q (EuclideanSpace.single m 1))
  rw [Q.inner_map_map] at h
  simp only [transpose_apply, mat]
  rw [h]
  simp [EuclideanSpace.inner_single_left]

theorem mat_apply (Q : V ≃ₗᵢ[ℝ] V) (x : V) (k : Fin 3) : Q x k = ∑ m, mat Q k m * x m := by
  have e : x = ∑ m, x m • (EuclideanSpace.single m 1 : V) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [e, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, mat]
  exact sum_congr rfl fun m _ => mul_comm _ _

/-! ### The best alignment -/

/-- The sum of the inner products. -/
def align (Y P : Config n) : ℝ := ∑ i, ⟪P i, Y i⟫

theorem mass_align {Y P : Config n} (hY : ∀ i, ‖Y i‖ = 1) (hP : ∀ i, ‖P i‖ = 1) : mass (Y - P) = 2 * n - 2 * align Y P := by
  unfold mass align
  have : ∀ i, ‖(Y - P) i‖ ^ 2 = 2 - 2 * ⟪P i, Y i⟫ := fun i => by
    rw [Pi.sub_apply, norm_sub_sq_real, hY, hP, real_inner_comm]; ring
  simp only [this, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem align_mat (Y P : Config n) (Q : V ≃ₗᵢ[ℝ] V) :
    align (Q ∘ Y) P = Align.alignF (fun i => (Y i).ofLp) (fun i => (P i).ofLp) (mat Q) := by
  unfold align Align.alignF
  refine sum_congr rfl fun i _ => ?_
  rw [← dot_inner]
  refine sum_congr rfl fun k _ => ?_
  rw [Function.comp_apply, mat_apply]
  rfl

theorem align_orth (Y P : Config n) {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) :
    align (ofOrth hU ∘ Y) P = Align.alignF (fun i => (Y i).ofLp) (fun i => (P i).ofLp) U := by
  unfold align Align.alignF
  refine sum_congr rfl fun i _ => ?_
  rw [← dot_inner]
  rfl

/-- There is a best alignment, and it is a critical one. -/
theorem exists_best (Y P : Config n) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, (∀ Q' : V ≃ₗᵢ[ℝ] V, align (Q' ∘ Y) P ≤ align (Q ∘ Y) P) ∧
      ∀ k l : Fin 3, ∑ i, Q (Y i) k * P i l = ∑ i, Q (Y i) l * P i k := by
  let y : Fin n → Fin 3 → ℝ := fun i => (Y i).ofLp
  let p : Fin n → Fin 3 → ℝ := fun i => (P i).ofLp
  have hcont : ContinuousOn (Align.alignF y p) {U : Matrix (Fin 3) (Fin 3) ℝ | U ∈ orthogonalGroup (Fin 3) ℝ} := by
    refine Continuous.continuousOn ?_
    unfold Align.alignF
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun k _ => continuous_const.mul ?_
    exact (continuous_apply k).comp (continuous_id.matrix_mulVec continuous_const)
  obtain ⟨U, hU, hmax⟩ := Align.isCompact_orth.exists_isMaxOn ⟨1, Submonoid.one_mem (orthogonalGroup (Fin 3) ℝ)⟩ hcont
  have hmax' := isMaxOn_iff.mp hmax
  refine ⟨ofOrth hU, fun Q' => ?_, ?_⟩
  · rw [align_mat, align_orth]
    exact hmax' _ (mat_mem Q')
  set S := Align.alignS y p U with hS
  have hle : ∀ G : Matrix (Fin 3) (Fin 3) ℝ, G ∈ orthogonalGroup (Fin 3) ℝ → ∑ k, ∑ m, G k m * S m k ≤ ∑ k, S k k := by
    intro G hG
    have h := hmax' (G * U) (Submonoid.mul_mem _ hG hU)
    rw [Align.alignF_mul, Align.alignF_eq_trace] at h
    exact h
  have h01 : S 0 1 = S 1 0 := by
    have := Align.plane_zero (A := S 0 0 + S 1 1) (B := S 0 1 - S 1 0) fun c s hcs => by
      have h := hle (Align.rot01 c s) (Align.rot01_mem hcs)
      simp [Align.rot01, Align.sum3] at h
      linarith
    linarith
  have h02 : S 0 2 = S 2 0 := by
    have := Align.plane_zero (A := S 0 0 + S 2 2) (B := S 0 2 - S 2 0) fun c s hcs => by
      have h := hle (Align.rot02 c s) (Align.rot02_mem hcs)
      simp [Align.rot02, Align.sum3] at h
      linarith
    linarith
  have h12 : S 1 2 = S 2 1 := by
    have := Align.plane_zero (A := S 1 1 + S 2 2) (B := S 1 2 - S 2 1) fun c s hcs => by
      have h := hle (Align.rot12 c s) (Align.rot12_mem hcs)
      simp [Align.rot12, Align.sum3] at h
      linarith
    linarith
  intro k l
  change S k l = S l k
  fin_cases k <;> fin_cases l
  · rfl
  · exact h01
  · exact h02
  · exact h01.symm
  · rfl
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · rfl

/-! ### Relabelling and turning -/

theorem mass_perm (d : Config n) (σ : Equiv.Perm (Fin n)) : mass (d ∘ σ) = mass d := Equiv.sum_comp σ fun i => ‖d i‖ ^ 2
theorem mass_map (Q : V ≃ₗᵢ[ℝ] V) (Y Z : Config n) : mass (Q ∘ Y - Q ∘ Z) = mass (Y - Z) := by
  unfold mass
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, Function.comp_apply, Function.comp_apply, ← map_sub, Q.norm_map]; rfl

theorem chord_symm (Y : Config n) (i j : Fin n) : chord Y i j = chord Y j i := norm_sub_rev _ _

theorem Far.perm {sep : ℝ} {Y : Config n} (h : Far sep Y) (σ : Equiv.Perm (Fin n)) : Far sep (Y ∘ σ) := by
  intro i j ij
  change sep ≤ chord Y (σ i) (σ j)
  rcases lt_or_gt_of_ne (σ.injective.ne ij.ne) with c | c
  · exact h _ _ c
  · rw [chord_symm]; exact h _ _ c
theorem Far.map {sep : ℝ} {Y : Config n} (h : Far sep Y) (Q : V ≃ₗᵢ[ℝ] V) : Far sep (Q ∘ Y) := fun i j ij => by
  rw [chord_map]; exact h i j ij

theorem Congruent.of_turned {X Y : Config n} {Q : V ≃ₗᵢ[ℝ] V} {σ : Equiv.Perm (Fin n)} (h : Congruent (Q ∘ Y ∘ σ) X) :
    Congruent Y X := by
  obtain ⟨U, τ, e⟩ := h
  refine ⟨U.trans Q.symm, σ.symm.trans τ, fun i => ?_⟩
  have := e (σ.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  rw [LinearIsometryEquiv.trans_apply, Equiv.trans_apply, ← this, Q.symm_apply_apply]

/-- **The nearest copy.** Some turned and relabelled `Y` is a rival in the tube of a centre, and no copy is nearer. -/
theorem exists_nearest [Finite ι] {X Y : Config n} {C : ι → Config n} {sep : ℝ} (hC : ∀ a i, ‖C a i‖ = 1)
    (hy : admissible Y) (sy : stationary Y) (le : energy Y ≤ energy X) (far : Far sep Y) (b₀ : ι) :
    ∃ (a : ι) (σ : Equiv.Perm (Fin n)) (Q : V ≃ₗᵢ[ℝ] V), Rival X C sep a (Q ∘ Y ∘ σ) ∧
      ∀ (b : ι) (τ : Equiv.Perm (Fin n)) (Q' : V ≃ₗᵢ[ℝ] V), mass (Q ∘ Y ∘ σ - C a) ≤ mass (Q' ∘ Y - C b ∘ τ) := by
  have : Nonempty ι := ⟨b₀⟩
  choose B hB hg using fun p : ι × Equiv.Perm (Fin n) => exists_best Y (C p.1 ∘ p.2)
  obtain ⟨⟨a, σ⟩, hmin⟩ := Finite.exists_min fun p : ι × Equiv.Perm (Fin n) => mass (B p ∘ Y - C p.1 ∘ p.2)
  set Q := B (a, σ) with hQ
  have uQ : ∀ (Q : V ≃ₗᵢ[ℝ] V) i, ‖(Q ∘ Y) i‖ = 1 := fun Q i => by rw [Function.comp_apply, Q.norm_map, hy.2]
  have all : ∀ (b : ι) (τ : Equiv.Perm (Fin n)) (Q' : V ≃ₗᵢ[ℝ] V), mass (Q ∘ Y - C a ∘ σ) ≤ mass (Q' ∘ Y - C b ∘ τ) := by
    intro b τ Q'
    refine (hmin (b, τ)).trans ?_
    have uP : ∀ i, ‖(C b ∘ τ) i‖ = 1 := fun i => hC _ _
    change mass (B (b, τ) ∘ Y - C b ∘ τ) ≤ _
    rw [mass_align (uQ _) uP, mass_align (uQ _) uP]
    have : align (Q' ∘ Y) (C b ∘ τ) ≤ align (B (b, τ) ∘ Y) (C b ∘ τ) := hB (b, τ) Q'
    linarith
  have key : mass (Q ∘ Y ∘ σ.symm - C a) = mass (Q ∘ Y - C a ∘ σ) := by
    rw [← mass_perm (Q ∘ Y ∘ σ.symm - C a) σ]
    congr 1
    funext i
    simp
  refine ⟨a, σ.symm, Q, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun b τ Q' => key.trans_le (all b τ Q')⟩
  · exact ⟨Q.injective.comp (hy.1.comp σ.symm.injective), fun i => uQ Q _⟩
  · exact stationary_map (stationary_perm sy σ.symm) Q
  · rw [energy_map, energy_perm]; exact le
  · exact (far.perm σ.symm).map Q
  · intro k l
    have e : ∀ k l, ∑ i, (Q ∘ Y ∘ σ.symm - C a) i k * C a i l =
        ∑ i, Q (Y i) k * (C a ∘ σ) i l - ∑ i, C a i k * C a i l := by
      intro k l
      rw [← Equiv.sum_comp σ.symm fun i => Q (Y i) k * (C a ∘ σ) i l, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp [sub_mul]
    rw [e, e, hg (a, σ) k l]
    exact congrArg _ (sum_congr rfl fun i _ => mul_comm _ _)
  · intro b τ Q'
    rw [key]
    refine (all b (σ.trans τ) (Q.trans Q'.symm)).trans (le_of_eq ?_)
    rw [← mass_map Q', ← mass_perm (Q ∘ Y ∘ σ.symm - Q' ∘ C b ∘ τ) σ]
    congr 1
    funext i
    simp

theorem FrameLower.perm {X : Config n} {α : ℝ} (h : FrameLower X α) (σ : Equiv.Perm (Fin n)) : FrameLower (X ∘ σ) α := fun v =>
  (h v).trans (le_of_eq (Equiv.sum_comp σ fun i => ⟪X i, v⟫ ^ 2).symm)

/-- The radius of the ball in the Gram distance bounds the distance after alignment. -/
theorem radius_bound {α R2 T g t : ℝ} (radius : 0 ≤ R2 ∧ R2 < α) (small : 12 * T < α ^ 2)
    (limit : T ≤ α * R2 - 5 * R2 ^ 2 / 12) (hg : g ≤ T) (h1 : t ^ 2 / 12 ≤ g) (h2 : α * t - 5 * t ^ 2 / 12 ≤ g) : t ≤ R2 := by
  have ht : t < α := by
    by_contra! e
    have m := pow_le_pow_left₀ (radius.1.trans radius.2.le) e 2
    linarith only [m, small, hg, h1]
  by_contra! e
  have pos : 0 < 12 * α - 5 * (t + R2) := by linarith [radius.2]
  linarith only [h2, hg, limit, mul_pos (sub_pos.mpr e) pos]

/-- **The net theorem.** -/
theorem net : NetStatement := by
  intro n ι _ X C sep T R2 α N Y hy sy le far neq a₀ σ₀
  by_contra! hG
  obtain ⟨Q₀, -, h1, h2⟩ := gram_aligned (X := C a₀ ∘ σ₀) (fun i => N.unit _ _) (FrameLower.perm (N.frame a₀) σ₀) hy.2
  have r0 := radius_bound N.radius N.small N.limit hG h1 h2
  obtain ⟨a, σ, Q, rv, all⟩ := exists_nearest (C := C) N.unit hy sy le far a₀
  have r := (all a₀ σ₀ Q₀).trans r0
  obtain ⟨lo, hi, hl, hh, cl⟩ := N.chain a _ (sum_nonneg fun _ _ => sq_nonneg _) r
  exact neq (cl _ rv hl hh).of_turned

/-- The rounding of the Gram entries of a copy. -/
theorem box : BoxStatement := by
  intro n ι _ X C sep T R2 α N Y hy sy le far neq a σ z t hz hT hn ht
  have G := net N hy sy le far neq a σ
  by_contra! h
  set f : Fin n → Fin n → ℝ := fun i j => ⟪Y i, Y j⟫ - (z i j : ℝ) / 10 ^ 11 with hf
  set A := pairSum fun i j => f i j ^ 2 with hA
  have e : gram (C a ∘ σ) Y ≤ pairSum fun i j => (1 + 1 / 2 ^ 33) * f i j ^ 2 + (1 + 2 ^ 33) * (1 / 10 ^ 22) := by
    refine pairSum_le fun i j ij => ?_
    have w := hz i j ij
    set δ : ℝ := ⟪C a (σ i), C a (σ j)⟫ - (z i j : ℝ) / 10 ^ 11 with hδ
    have d : δ ^ 2 ≤ 1 / 10 ^ 22 := by
      have : (10 ^ 11 * δ) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        have e : (10:ℝ) ^ 11 * δ = 10 ^ 11 * ⟪C a (σ i), C a (σ j)⟫ - (z i j : ℝ) := by rw [hδ]; ring
        rw [e]
        exact pow_le_one₀ (abs_nonneg _) w
      rw [le_div_iff₀ (by positivity)]
      linarith
    have q : ⟪Y i, Y j⟫ - ⟪(C a ∘ σ) i, (C a ∘ σ) j⟫ = f i j - δ := by
      simp only [hf, hδ, Function.comp_apply]; ring
    rw [q]
    have s := sq_nonneg ((1 / 2 ^ 16) * f i j + 2 ^ 17 * δ)
    have s' := sq_nonneg (f i j + 2 ^ 33 * δ)
    have := mul_le_mul_of_nonneg_left d (by positivity : (0:ℝ) ≤ 1 + 2 ^ 33)
    linarith
  have A0 : 0 ≤ A := sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> [exact sq_nonneg _; exact le_rfl]
  have c : pairSum (fun _ _ : Fin n => (1:ℝ)) ≤ 1024 := by
    calc pairSum (fun _ _ : Fin n => (1:ℝ)) ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1:ℝ) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => by split <;> norm_num
      _ = (n:ℝ) * n := by simp
      _ ≤ 32 * 32 := by
          have : (n:ℝ) ≤ 32 := by exact_mod_cast hn
          exact mul_le_mul this this (Nat.cast_nonneg _) (by norm_num)
      _ = 1024 := by norm_num
  rw [pairSum_add, pairSum_mul, show pairSum (fun _ _ : Fin n => (1 + 2 ^ 33) * (1 / 10 ^ 22) : Fin n → Fin n → ℝ) =
    (1 + 2 ^ 33) * (1 / 10 ^ 22) * pairSum (fun _ _ : Fin n => (1:ℝ)) by rw [← pairSum_mul]; simp only [mul_one]] at e
  have h' : A ≤ (t:ℝ) / 10 ^ 11 := h
  have tT : (t:ℝ) / 10 ^ 11 ≤ T - 1000 / 10 ^ 11 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have := mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ (1 + 2 ^ 33) * (1 / 10 ^ 22))
  have a4 : A ≤ 4 := by linarith
  norm_num at this e tT
  linarith

end Net
