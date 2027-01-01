module
public import T30.Net.Nearest

@[expose] public section

/-! The comparison of a rival with a centre that need not be stationary: the force of the centre enters linearly. -/
noncomputable section
namespace Net
open Finset T30.Ball
open scoped RealInnerProductSpace
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {n : ℕ} {ι : Type}

/-- The tangential force. -/
def force (Z : Config n) (i : Fin n) : V := ∑ j, (‖Z i - Z j‖⁻¹) ^ 3 • (Z j - ⟪Z i, Z j⟫ • Z i)

/-- The sum of the inner products. -/
def dotC (A B : Config n) : ℝ := ∑ i, ⟪A i, B i⟫

theorem dotC_le (A B : Config n) {φ : ℝ} (h0 : 0 ≤ φ) (h : mass A ≤ φ ^ 2) : |dotC A B| ≤ φ * √(mass B) := by
  have B0 : 0 ≤ mass B := sum_nonneg fun _ _ => sq_nonneg _
  have a : |dotC A B| ≤ ∑ i, ‖A i‖ * ‖B i‖ :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_real_inner_le_norm _ _)
  have b := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖A i‖) (fun i => ‖B i‖)
  have c : (∑ i, ‖A i‖ * ‖B i‖) ^ 2 ≤ (φ * √(mass B)) ^ 2 := by
    refine b.trans ?_
    rw [mul_pow, Real.sq_sqrt B0]
    exact mul_le_mul_of_nonneg_right h B0
  exact a.trans (abs_le_of_sq_le_sq' c (by positivity)).2

theorem stationary_force {Z : Config n} (h : stationary Z) : mass (force Z) ≤ 0 ^ 2 := by
  have : ∀ i, force Z i = 0 := h
  simp [mass, this]

/-- The force equations against a field `d` with `⟪zᵢ, dᵢ⟫ = c |dᵢ|²`, pair by pair. -/
theorem force_pairs_dot {Z d : Config n} (hz : ∀ i, ‖Z i‖ = 1) {c : ℝ} (hd : ∀ i, ⟪Z i, d i⟫ = c * ‖d i‖ ^ 2) :
    pairSum (fun i j => (‖Z i - Z j‖⁻¹) ^ 3 *
      (c * ‖Z i - Z j‖ ^ 2 / 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) - ⟪Z i - Z j, d i - d j⟫)) = dotC (force Z) d := by
  let f := fun i j => (‖Z i - Z j‖⁻¹) ^ 3 * (⟪Z j, d i⟫ - ⟪Z i, Z j⟫ * ⟪Z i, d i⟫)
  have tot : ∑ i, ∑ j, f i j = dotC (force Z) d := by
    refine sum_congr rfl fun i _ => ?_
    simp only [f, force, sum_inner, real_inner_smul_left, inner_sub_left]
  rw [sum_diag_cross univ f] at tot
  have diag (i) : f i i = 0 := by simp [f]
  simp only [diag, sum_const_zero, zero_add] at tot
  rw [← tot]
  refine pairSum_congr fun i j _ => ?_
  have s2 : ‖Z i - Z j‖ ^ 2 = 2 - 2 * ⟪Z i, Z j⟫ := by rw [norm_sub_sq_real, hz, hz]; ring
  have c1 : ⟪Z j, Z i⟫ = ⟪Z i, Z j⟫ := real_inner_comm _ _
  simp only [f, norm_sub_rev (Z j) (Z i), c1, hd, s2, inner_sub_left, inner_sub_right]
  ring

theorem force_identity_dot {X Y : Config n} (hx : ∀ i, ‖X i‖ = 1) (hy : ∀ i, ‖Y i‖ = 1) (sy : stationary Y) (γ : ℝ) :
    (1 + 2 * γ) * (energy Y - energy X) - (1 + γ) * dotC (force X) (Y - X) = pairSum fun i j =>
      (1 + 2 * γ) * (‖Y i - Y j‖⁻¹ - ‖X i - X j‖⁻¹) +
      (1 + γ) * ((‖X i - X j‖⁻¹) ^ 3 * (‖X i - X j‖ ^ 2 / 4 * (‖(Y - X) i‖ ^ 2 + ‖(Y - X) j‖ ^ 2) +
        ⟪X i - X j, (Y - X) i - (Y - X) j⟫)) -
      γ * ((‖Y i - Y j‖⁻¹) ^ 3 * (‖Y i - Y j‖ ^ 2 / 4 * (‖(Y - X) i‖ ^ 2 + ‖(Y - X) j‖ ^ 2) -
        ⟪Y i - Y j, (Y - X) i - (Y - X) j⟫)) := by
  have jx := force_pairs_dot hx (radial_left hx hy)
  have jy := force_pairs hy sy (radial_right hx hy)
  symm
  refine (pairSum_congr fun i j _ => ?_).trans
    (((pairSum_add _ _).trans (congrArg₂ (· + ·) ((pairSum_add _ _).trans (congrArg₂ (· + ·)
      ((pairSum_add _ _).trans (congrArg₂ (· + ·) (pairSum_mul (1 + 2 * γ) fun i j => ‖Y i - Y j‖⁻¹)
        (pairSum_mul (-(1 + 2 * γ)) fun i j => ‖X i - X j‖⁻¹)))
      ((pairSum_mul (-(1 + γ)) _).trans (congrArg _ jx))))
      ((pairSum_mul (-γ) _).trans (congrArg _ jy)))).trans ?_)
  · ring
  · rw [← energy_pairSum, ← energy_pairSum]; ring

/-- The pair polynomials are below the energy difference and the work of the force. -/
theorem polSum_upper {X Y : Config n} (hx : ∀ i, ‖X i‖ = 1) (hY : admissible Y) (sy : stationary Y) {γ R2 sep : ℝ}
    (hR : mass (Y - X) ≤ R2) (far : Far sep Y) (w : Fin n → Fin n → Fin 11 → ℝ)
    (slots : ∀ i j, i < j → SlotOK γ R2 (w i j) (chord X i j) sep 2) :
    polSum X w (Y - X) ≤ (1 + 2 * γ) * (energy Y - energy X) - (1 + γ) * dotC (force X) (Y - X) := by
  rw [force_identity_dot hx hY.2 sy γ]
  set d := Y - X with hd
  refine pairSum_le fun i j hij => ?_
  have h1 : sep ≤ ‖Y i - Y j‖ := far i j hij
  have h2 : ‖Y i - Y j‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hY.2, hY.2]; norm_num)
  have vy : Y i - Y j = (X i - X j) + (d i - d j) := by rw [hd]; simp only [Pi.sub_apply]; abel
  have two : ‖d i‖ ^ 2 + ‖d j‖ ^ 2 ≤ mass d := by
    rw [mass, ← sum_pair hij.ne (f := fun k => ‖d k‖ ^ 2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have par : ‖d i - d j‖ ^ 2 ≤ 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) := by
    have := parallelogram_law_with_norm ℝ (d i) (d j)
    nlinarith [mul_self_nonneg ‖d i + d j‖]
  have e : ‖Y i - Y j‖ ^ 2 = ‖X i - X j‖ ^ 2 + 2 * ⟪X i - X j, d i - d j⟫ + ‖d i - d j‖ ^ 2 := by
    rw [vy, norm_add_sq_real]
  have tri : (‖Y i - Y j‖ - ‖X i - X j‖) ^ 2 ≤ ‖d i - d j‖ ^ 2 := by
    have t := abs_norm_sub_norm_le (Y i - Y j) (X i - X j)
    rw [vy, add_sub_cancel_left, ← vy] at t
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) t 2
  have B := slots i j hij ‖Y i - Y j‖ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2)
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hY.1.ne hij.ne))) h1 h2 tri (by linarith) (by linarith) (sharp hx hY.2 i j)
  have ep : (‖Y i - Y j‖ ^ 2 - chord X i j ^ 2 - ‖d i - d j‖ ^ 2) / 2 = ⟪X i - X j, d i - d j⟫ := by
    rw [e, chord]; ring
  rw [ep] at B
  refine B.trans (le_of_eq ?_)
  have ip : ⟪Y i - Y j, d i - d j⟫ = ⟪X i - X j, d i - d j⟫ + ‖d i - d j‖ ^ 2 := by
    rw [vy, inner_add_left, real_inner_self_eq_norm_sq]
  rw [ip, truth, chord, sub_add_cancel]

/-- In the cell of `C a` no copy of a centre is nearer. -/
def Cell (C : ι → Config n) (a : ι) (d : Config n) : Prop :=
  ∀ (b : ι) (τ : Equiv.Perm (Fin n)) (Q : V ≃ₗᵢ[ℝ] V), mass d ≤ mass (d - (Q ∘ C b ∘ τ - C a))

/-- Positivity of the pair polynomials on a piece of the cell. -/
def PosOn (C : ι → Config n) (a : ι) (w : Fin n → Fin n → Fin 11 → ℝ) (lo R2 c0 μ : ℝ) : Prop :=
  ∀ d : Config n, (∀ i, ‖C a i + d i‖ = 1) → Gauge (C a) d → 0 < mass d → lo ≤ mass d → mass d ≤ R2 → Cell C a d →
    μ * √(mass d) < polSum (C a) w d + c0

/-- **A piece of the tube from its certificate.** -/
theorem clear_of_pos {X : Config n} {C : ι → Config n} {a : ι} {sep lo R2 γ φ c0 : ℝ} {w : Fin n → Fin n → Fin 11 → ℝ}
    (hC : ∀ i, ‖C a i‖ = 1) (hγ : 0 ≤ γ) (φ0 : 0 ≤ φ) (hF : mass (force (C a)) ≤ φ ^ 2)
    (hc : c0 ≤ (1 + 2 * γ) * (energy (C a) - energy X)) (zero : C a = X ∨ 0 < c0)
    (slots : ∀ i j, i < j → SlotOK γ R2 (w i j) (chord (C a) i j) sep 2)
    (pos : PosOn C a w lo R2 c0 ((1 + γ) * φ)) : Clear X C sep a lo R2 := by
  intro Y rv hl hh
  have g1 : 0 < 1 + 2 * γ := by linarith
  rcases (sum_nonneg fun _ _ => sq_nonneg _ : 0 ≤ mass (Y - C a)).eq_or_lt with h | hp
  · have e : Y = C a := funext fun i => by
      have e := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h.symm i (mem_univ i)
      exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (two_ne_zero)).mp e))
    rcases zero with z | z
    · rw [e, z]; exact ⟨LinearIsometryEquiv.refl ℝ V, Equiv.refl _, fun i => rfl⟩
    · have := rv.low
      rw [e] at this
      nlinarith
  · have up := polSum_upper hC rv.adm rv.stat hh rv.far w slots
    have low := pos (Y - C a) (fun i => by rw [Pi.sub_apply, add_sub_cancel]; exact rv.adm.2 i) rv.gauge hp hl hh
      fun b τ Q => by rw [sub_sub_sub_cancel_right]; exact rv.near b τ Q
    have f := (abs_le.mp (dotC_le (force (C a)) (Y - C a) φ0 hF)).1
    have f' := mul_le_mul_of_nonneg_left f (show 0 ≤ 1 + γ by linarith)
    have en := mul_le_mul_of_nonneg_left rv.low g1.le
    exfalso
    linarith

/-! ### Linear functions that are nonnegative on a piece -/

theorem mass_sub (d D : Config n) : mass (d - D) = mass d - 2 * dotC D d + mass D := by
  unfold mass dotC
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, norm_sub_sq_real, real_inner_comm]

theorem dotC_sub_left (A B d : Config n) : dotC (A - B) d = dotC A d - dotC B d := by
  unfold dotC
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [Pi.sub_apply, inner_sub_left]

/-- `|d|² = -2⟨C, d⟩` on the sphere. -/
theorem mass_linear {C d : Config n} (hC : ∀ i, ‖C i‖ = 1) (hd : ∀ i, ‖C i + d i‖ = 1) : mass d = -2 * dotC C d := by
  unfold mass dotC
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have := norm_add_sq_real (C i) (d i)
  rw [hC, hd] at this
  linarith

/-- A bisecting plane: `⟨D, d⟩ ≤ |D|² / 2` for the difference `D` of two copies. -/
theorem Cell.dot_le {C : ι → Config n} {a : ι} {d : Config n} (h : Cell C a d) (b : ι) (τ : Equiv.Perm (Fin n))
    (Q : V ≃ₗᵢ[ℝ] V) : dotC (Q ∘ C b ∘ τ - C a) d ≤ mass (Q ∘ C b ∘ τ - C a) / 2 := by
  have := h b τ Q
  rw [mass_sub] at this
  linarith

/-- A function `c + ⟨W, d⟩` is nonnegative if `W` is near `k • A` and `k ⟨A, d⟩` has a lower bound. -/
theorem fun_nonneg {W A d : Config n} {c k m δ R : ℝ} (hm : m ≤ k * dotC A d) (hδ : 0 ≤ δ)
    (near : mass (W - k • A) ≤ δ ^ 2) (hR : √(mass d) ≤ R) (hc : δ * R ≤ c + m) : 0 ≤ c + dotC W d := by
  have a := (abs_le.mp (dotC_le (W - k • A) d hδ near)).1
  rw [dotC_sub_left] at a
  have b : dotC (k • A) d = k * dotC A d := by
    unfold dotC
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, real_inner_smul_left]
  have := mul_le_mul_of_nonneg_left hR hδ
  linarith

end Net
