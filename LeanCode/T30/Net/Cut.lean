module
public import T30.Net.Geo

@[expose] public section

/-! Soundness of the kernel checks of the frame and of the linear functions. -/
noncomputable section
namespace Net
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option Elab.async false
open Finset T30.Ball T30.Ball.Cert CAP
open scoped RealInnerProductSpace
variable {n : ℕ} {Z : Cert}

/-! ### The frame -/

theorem frame_sound {xs al : ℕ} {C : Config n} (h : frameOk xs n al = true) (hc : ∀ i : Fin n, Close (xPt xs i) (C i))
    (hC : ∀ i, ‖C i‖ = 1) : FrameLower C (al / 2 ^ 20) := by
  intro v
  let e := fun f g : V3 ℤ → ℤ => ∑ i ∈ range n, f (xPt xs i) * g (xPt xs i)
  have ee : ∀ f g : V3 ℤ → ℤ, sumN intAr (fun i => Int.mul (f (xPt xs i)) (g (xPt xs i))) n = e f g := fun f g => by
    rw [intAr_eq, sumN_eq]; rfl
  simp only [frameOk, ee, Bool.and_eq_true, Int.ble'_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have ofn : ∀ m : ℕ, Int.ofNat m = (m : ℤ) := fun _ => rfl
  have na : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have nm : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  have np : ∀ a b : ℕ, Nat.pow a b = a ^ b := fun _ _ => rfl
  simp only [ofn, na, nm, np, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, Nat.cast_ofNat] at h1 h2 h3
  have h1 : |(e V3.x V3.y : ℝ)| + |(e V3.x V3.z : ℝ)| + (al * 2 ^ 48 + n * 2 ^ 38) ≤ e V3.x V3.x := by exact_mod_cast h1
  have h2 : |(e V3.x V3.y : ℝ)| + |(e V3.y V3.z : ℝ)| + (al * 2 ^ 48 + n * 2 ^ 38) ≤ e V3.y V3.y := by exact_mod_cast h2
  have h3 : |(e V3.x V3.z : ℝ)| + |(e V3.y V3.z : ℝ)| + (al * 2 ^ 48 + n * 2 ^ 38) ≤ e V3.z V3.z := by exact_mod_cast h3
  have ex : ∑ i : Fin n, ⟪vec (xPt xs i), v⟫ ^ 2 = e V3.x V3.x * v 0 ^ 2 + e V3.y V3.y * v 1 ^ 2 + e V3.z V3.z * v 2 ^ 2 +
      2 * (e V3.x V3.y * (v 0 * v 1)) + 2 * (e V3.x V3.z * (v 0 * v 2)) + 2 * (e V3.y V3.z * (v 1 * v 2)) := by
    have c : ∀ f g : V3 ℤ → ℤ, (e f g : ℝ) = ∑ i : Fin n, (f (xPt xs i) : ℝ) * g (xPt xs i) := fun f g => by
      simp only [e]; push_cast; rw [sum_range]
    simp only [c, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_xyz, vec0, vec1, vec2]
    ring
  have two : ∀ E a b : ℝ, -(|E| * (a ^ 2 + b ^ 2)) ≤ 2 * (E * (a * b)) := fun E a b => by
    have := abs_le.mp (le_refl |E|)
    rcases abs_cases E with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [mul_nonneg (abs_nonneg E) (sq_nonneg (a + b)), mul_nonneg (abs_nonneg E) (sq_nonneg (a - b))]
  have t1 := two (e V3.x V3.y) (v 0) (v 1)
  have t2 := two (e V3.x V3.z) (v 0) (v 2)
  have t3 := two (e V3.y V3.z) (v 1) (v 2)
  have k1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (v 0))
  have k2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (v 1))
  have k3 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (v 2))
  have low : (al * 2 ^ 48 + n * 2 ^ 38) * ‖v‖ ^ 2 ≤ ∑ i : Fin n, ⟪vec (xPt xs i), v⟫ ^ 2 := by
    rw [ex, norm_xyz]
    linarith
  have one : ∀ i : Fin n, ⟪vec (xPt xs i), v⟫ ^ 2 - 2 ^ 38 * ‖v‖ ^ 2 ≤ 2 ^ 68 * ⟪C i, v⟫ ^ 2 := fun i => by
    have a : (2 : ℝ) ^ 34 * ⟪C i, v⟫ = ⟪vec (xPt xs i), v⟫ + ⟪(2 : ℝ) ^ 34 • C i - vec (xPt xs i), v⟫ := by
      rw [inner_sub_left, real_inner_smul_left]; ring
    have b : |⟪(2 : ℝ) ^ 34 • C i - vec (xPt xs i), v⟫| ≤ 2 * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (close_norm (hc i)) (norm_nonneg _))
    have c : |⟪vec (xPt xs i), v⟫| ≤ (2 ^ 34 + 2) * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (vec_le (hc i) (hC i)) (norm_nonneg _))
    rw [show (2 : ℝ) ^ 68 * ⟪C i, v⟫ ^ 2 = ((2 : ℝ) ^ 34 * ⟪C i, v⟫) ^ 2 by ring, a]
    generalize ⟪(2 : ℝ) ^ 34 • C i - vec (xPt xs i), v⟫ = q at b
    generalize ⟪vec (xPt xs i), v⟫ = p at c
    have m := mul_le_mul c b (abs_nonneg _) (by positivity)
    rw [← abs_mul] at m
    have m := (abs_le.mp m).1
    nlinarith [sq_nonneg q, sq_nonneg ‖v‖]
  have s := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => one i
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at s
  have : 2 ^ 68 * (al / 2 ^ 20 * ‖v‖ ^ 2) ≤ (2:ℝ) ^ 68 * ∑ i, ⟪C i, v⟫ ^ 2 := by
    refine le_trans (le_of_eq ?_) ((sub_le_sub_right low _).trans s)
    ring
  exact le_of_mul_le_mul_left this (by positivity)

/-! ### Linear functions -/

/-- The gradient of the function `a`. -/
def Piece.grad (K : Piece) (a : ℕ) : Config n := fun i => ((2:ℝ) ^ 34)⁻¹ • vec (K.lV a i)

theorem lin_grad (K : Piece) (a : ℕ) (d : Config n) :
    K.lin a (fun i => v3 (d i)) = 2 ^ 34 * ((K.lc a : ℝ) / 2 ^ 34 + dotC (K.grad a) d) := by
  have e : ∀ i : Fin n, lP (ringAr ℝ) K a i (v3 (d i)) = 2 ^ 34 * ⟪K.grad a i, d i⟫ := fun i => by
    have h2 := dots3 40 40 K.l ((3 * K.n + 1) * a + 3 * i) (v3 (d i))
    rw [show lP (ringAr ℝ) K a i (v3 (d i)) = _ from h2, Piece.grad, real_inner_smul_left, inner_xyz, vec0, vec1, vec2, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
    rfl
  rw [Piece.lin, sum_congr rfl fun i _ => e i, ← mul_sum, mul_add, mul_div_cancel₀ _ (by positivity)]
  rfl

theorem sqL_eq (hn : Z.K.n = n) (a : ℕ) : (Z.K.sqL a : ℝ) = 2 ^ 68 * mass (Z.K.grad a : Config n) := by
  have : Z.K.sqL a = ∑ i ∈ range Z.K.n, dI (Z.K.lV a i) (Z.K.lV a i) := by
    unfold Piece.sqL; rw [intAr_eq, sumN_eq]
  rw [this, hn, mass, mul_sum]
  push_cast
  rw [sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [Piece.grad, norm_smul, mul_pow, norm_vec, norm_inv, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  norm_num

theorem eqV_sound {v x : V3 ℤ} {k : ℤ} (h : eqV v x k = true) : vec v = (k : ℝ) • vec x := by
  simp only [eqV, Bool.and_eq_true, Int.beq'_eq] at h
  obtain ⟨a, b, c⟩ := h
  have p : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  rw [p] at a b c
  ext j
  fin_cases j <;> simp [vec, a, b, c]

theorem mass_le {W : Config n} {δ : ℝ} (n32 : n ≤ 32) (h : ∀ i, ‖W i‖ ≤ δ) : mass W ≤ 32 * δ ^ 2 := by
  have nR : (n : ℝ) ≤ 32 := by exact_mod_cast n32
  have : mass W ≤ ∑ _i : Fin n, δ ^ 2 := sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right nR (sq_nonneg _))

/-! ### Rotations from quaternions -/

/-- The orthogonal matrix of a quaternion and a sign. -/
def rotM (w x y z s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (s / (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2)) • !![w * w + x * x - y * y - z * z, 2 * (x * y - w * z), 2 * (x * z + w * y);
    2 * (x * y + w * z), w * w - x * x + y * y - z * z, 2 * (y * z - w * x);
    2 * (x * z - w * y), 2 * (y * z + w * x), w * w - x * x - y * y + z * z]

theorem rotM_mem {w x y z s : ℝ} (hs : s ^ 2 = 1) (h : 0 < w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) :
    rotM w x y z s ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have e : (s / (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = 1 := by
    rw [div_pow, hs]; field_simp
  unfold rotM
  generalize s / (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) = t at e ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> first | ring1 | linear_combination e

theorem quat_sound {q : ℕ} (neg : Bool) (h : 1 ≤ quatN q) : ∃ Q : V ≃ₗᵢ[ℝ] V, ∀ x : V3 ℤ, vec (quat q neg x) = (quatN q : ℝ) • Q (vec x) := by
  let w : ℝ := (dec 40 40 q 0 : ℤ)
  let x : ℝ := (dec 40 40 q 1 : ℤ)
  let y : ℝ := (dec 40 40 q 2 : ℤ)
  let z : ℝ := (dec 40 40 q 3 : ℤ)
  have e : (quatN q : ℝ) = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 := by
    simp only [quatN, w, x, y, z]; push_cast; ring
  have p : 0 < w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 := by
    rw [← e]; exact_mod_cast (show 0 < quatN q by omega)
  obtain ⟨s, hs, hv⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ v, vec (quat q neg v) = s • vec (quat q false v) := by
    cases neg
    · exact ⟨1, by norm_num, fun v => (one_smul _ _).symm⟩
    · refine ⟨-1, by norm_num, fun v => ?_⟩
      ext k
      fin_cases k <;> simp [vec, quat]
  refine ⟨ofOrth (rotM_mem hs p), fun v => ?_⟩
  rw [hv, e]
  ext k
  rw [PiLp.smul_apply, PiLp.smul_apply, ofOrth_apply, Fin.sum_univ_three, vec0, vec1, vec2]
  have r : ∀ t : ℝ, (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) * (s / (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) * t) = s * t := fun t => by
    rw [← mul_assoc, mul_div_cancel₀ _ p.ne']
  have key : ∀ a b c : ℝ, (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) • (s / (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) * a * v.x + s / (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) * b * v.y +
      s / (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) * c * v.z) = s * (a * v.x + b * v.y + c * v.z) := fun a b c => by
    rw [smul_eq_mul, ← r]; ring
  fin_cases k
  · refine Eq.trans ?_ (key (w * w + x * x - y * y - z * z) (2 * (x * y - w * z)) (2 * (x * z + w * y))).symm
    simp only [quat, cond_false, smul_eq_mul, Fin.zero_eta, vec0]
    push_cast
    simp only [w, x, y, z]
  · refine Eq.trans ?_ (key (2 * (x * y + w * z)) (w * w - x * x + y * y - z * z) (2 * (y * z - w * x))).symm
    simp only [quat, cond_false, smul_eq_mul, Fin.mk_one, vec1]
    push_cast
    simp only [w, x, y, z]
  · refine Eq.trans ?_ (key (2 * (x * z - w * y)) (2 * (y * z + w * x)) (w * w - x * x - y * y + z * z)).symm
    simp only [quat, cond_false, smul_eq_mul, Fin.reduceFinMk, vec2]
    push_cast
    simp only [w, x, y, z]

/-- The permutation of a packed table. -/
theorem perm_sound {tau : ℕ} (h : permOk n tau = true) : ∃ τ : Equiv.Perm (Fin n), ∀ i, (τ i : ℕ) = slot 6 tau i := by
  have h := fun i : Fin n => allB_iff h i i.isLt
  simp only [Bool.and_eq_true] at h
  have b : ∀ {a b : ℕ}, Nat.beq a b = true → a = b := Nat.eq_of_beq_eq_true
  exact ⟨⟨fun i => ⟨slot 6 tau i, Nat.blt_eq.mp (h i).1⟩, fun i => ⟨slot 6 tau (Nat.add n i), Nat.blt_eq.mp (h i).2.2.1⟩,
    fun i => Fin.ext (b (h i).2.1), fun i => Fin.ext (b (h i).2.2.2)⟩, fun i => rfl⟩

theorem near_sound {N : ℤ} {v x r : V3 ℤ} (h0 : 1 ≤ N) (h : nearOk N v x r = true) :
    ‖(N : ℝ) • vec v - ((N : ℝ) • vec x - vec r)‖ ≤ N * 7 := by
  simp only [nearOk, Bool.and_eq_true, Int.ble'_eq_true] at h
  obtain ⟨a, b, c⟩ := h
  have p : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have q : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  simp only [p, q, Int.natCast_natAbs] at a b c
  have N0 : (1 : ℝ) ≤ N := by exact_mod_cast h0
  refine norm_le_of (b := N * 4) (fun k => ?_) (by positivity) (by nlinarith [sq_nonneg (N : ℝ)])
  rw [mul_comm (N : ℝ) 4]
  fin_cases k
  · simpa using (show |(N : ℝ) * v.x - (N * x.x - r.x)| ≤ 4 * N by exact_mod_cast a)
  · simpa using (show |(N : ℝ) * v.y - (N * x.y - r.y)| ≤ 4 * N by exact_mod_cast b)
  · simpa using (show |(N : ℝ) * v.z - (N * x.z - r.z)| ≤ 4 * N by exact_mod_cast c)

/-! ### The kinds of functions -/

variable {ι : Type} {C : ι → Config n} {a : ι}

theorem plane_sound (hn : Z.K.n = n) (n32 : n ≤ 32) (hc : ∀ i : Fin n, Close (Z.K.xP i) (C a i)) {k : ℕ} {s : ℤ}
    (hs : s ^ 2 = 4) (h : allB (fun i => eqV (Z.K.lV k i) (xPt Z.K.xs i) s) Z.K.n = true) {d : Config n} {m : ℝ}
    (hm : m ≤ s * dotC (C a) d) (h1 : √(mass d) ≤ 1) (hk : (23 : ℝ) / 2 ^ 34 ≤ (Z.K.lc k : ℝ) / 2 ^ 34 + m) :
    0 ≤ (Z.K.lc k : ℝ) / 2 ^ 34 + dotC (Z.K.grad k) d := by
  refine fun_nonneg (A := C a) (k := s) (m := m) (δ := 23 / 2 ^ 34) hm (by positivity) ?_ h1 (by rw [mul_one]; exact hk)
  have s2 : |(s : ℝ)| = 2 := by
    have : |(s : ℝ)| ^ 2 = 2 ^ 2 := by rw [sq_abs]; exact_mod_cast hs
    exact (pow_left_inj₀ (abs_nonneg _) (by norm_num) two_ne_zero).mp this
  refine (mass_le n32 (δ := 4 / 2 ^ 34) fun i => ?_).trans (by norm_num)
  have e := eqV_sound (allB_iff h i (by rw [hn]; exact i.isLt))
  rw [show ((Z.K.grad k : Config n) - (s : ℝ) • C a) i = (-(s : ℝ) * (2 ^ 34)⁻¹) • ((2:ℝ) ^ 34 • C a i - vec (Z.K.xP i)) by
    rw [Pi.sub_apply, Pi.smul_apply, Piece.grad, e, smul_sub, smul_smul, smul_smul, show -(s : ℝ) * (2 ^ 34)⁻¹ * 2 ^ 34 = -s by field_simp]
    change ((2 ^ 34 : ℝ)⁻¹ * s) • vec (Z.K.xP i) - _ = _
    module, norm_smul, norm_mul, norm_neg, Real.norm_eq_abs, s2, norm_inv, Real.norm_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_left (close_norm (hc i)) (by positivity : (0:ℝ) ≤ 2 * (2 ^ 34)⁻¹)
  refine this.trans (le_of_eq (by norm_num))

theorem cut_sound (hn : Z.K.n = n) (n32 : n ≤ 32) (hC : ∀ i, ‖C a i‖ = 1) (hc : ∀ i : Fin n, Close (Z.K.xP i) (C a i)) {b : ι} {xb : ℕ}
    (hb : ∀ i, ‖C b i‖ = 1) (cb : ∀ i : Fin n, Close (xPt xb i) (C b i)) {k tau q : ℕ} {neg : Bool} (ht : permOk Z.K.n tau = true)
    (hq : 1 ≤ quatN q) (h : allB (fun i => nearOk (quatN q) (Z.K.lV k i) (xPt Z.K.xs i) (quat q neg (xPt xb (slot 6 tau i)))) Z.K.n = true)
    (hk : Z.K.sqL k + 819 * 2 ^ 35 ≤ Z.K.lc k * 2 ^ 35) {d : Config n} (h1 : √(mass d) ≤ 1) (cell : Cell C a d) :
    0 ≤ (Z.K.lc k : ℝ) / 2 ^ 34 + dotC (Z.K.grad k) d := by
  rw [hn] at ht
  obtain ⟨τ, hτ⟩ := perm_sound ht
  obtain ⟨Q, hQ⟩ := quat_sound neg hq
  have N0 : (0 : ℝ) < quatN q := by exact_mod_cast (show 0 < quatN q by omega)
  set D : Config n := Q ∘ C b ∘ τ - C a with hD
  have dl := cell.dot_le b τ Q
  rw [← hD] at dl
  have near : mass (Z.K.grad k - (-1 : ℝ) • D) ≤ (63 / 2 ^ 34) ^ 2 := by
    refine (mass_le n32 (δ := 11 / 2 ^ 34) fun i => ?_).trans (by norm_num)
    have e := near_sound hq (allB_iff h i (by rw [hn]; exact i.isLt))
    rw [hQ, ← smul_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg N0.le] at e
    have e := le_of_mul_le_mul_left e N0
    rw [show ((Z.K.grad k : Config n) - (-1 : ℝ) • D) i = (2 ^ 34 : ℝ)⁻¹ • ((vec (Z.K.lV k i) - (vec (xPt Z.K.xs i) - Q (vec (xPt xb (slot 6 tau i))))) +
        Q ((2:ℝ) ^ 34 • C b (τ i) - vec (xPt xb (slot 6 tau i))) - ((2:ℝ) ^ 34 • C a i - vec (xPt Z.K.xs i))) by
      have t : ∀ v : V, v = (2 ^ 34 : ℝ)⁻¹ • ((2:ℝ) ^ 34 • v) := fun v => by rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rw [Pi.sub_apply, Pi.smul_apply, neg_one_smul, sub_neg_eq_add, Piece.grad, t (D i), ← smul_add, hD]
      congr 1
      simp only [Pi.sub_apply, Function.comp_apply, map_sub, map_smul, smul_sub]
      abel]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    have a1 := close_norm (hc i)
    have a2 : ‖Q ((2:ℝ) ^ 34 • C b (τ i) - vec (xPt xb (slot 6 tau i)))‖ ≤ 2 := by
      rw [Q.norm_map, ← hτ]; exact close_norm (cb (τ i))
    have := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add e a2)) a1))
      (by positivity : (0:ℝ) ≤ (2 ^ 34)⁻¹)
    exact this.trans (le_of_eq (by norm_num))
  refine fun_nonneg (A := D) (k := -1) (m := -(mass D / 2)) (δ := 63 / 2 ^ 34) (by linarith) (by positivity) near h1 ?_
  have s := sqL_eq (Z := Z) hn k
  have hk : (Z.K.sqL k : ℝ) + 819 * 2 ^ 35 ≤ Z.K.lc k * 2 ^ 35 := by exact_mod_cast hk
  rw [s] at hk
  have mD : mass D ≤ 12 ^ 2 := by
    refine (mass_le n32 (δ := 2) fun i => ?_).trans (by norm_num)
    exact (norm_sub_le _ _).trans (by rw [Function.comp_apply, Q.norm_map, Function.comp_apply, hb, hC]; norm_num)
  set E := Z.K.grad k - (-1 : ℝ) • D with hE
  have u := dotC_le D E (by norm_num) mD
  have r : √(mass E) ≤ 63 / 2 ^ 34 := Real.sqrt_le_iff.mpr ⟨by positivity, near⟩
  have v := mass_sub E D
  rw [show E - D = Z.K.grad k by rw [hE]; module] at v
  have E0 : 0 ≤ mass E := sum_nonneg fun _ _ => sq_nonneg _
  have := (abs_le.mp u).2
  linarith

/-- **The functions of a piece are nonnegative.** -/
theorem fn_sound (hn : Z.K.n = n) (n32 : n ≤ 32) {xc : ℕ → ℕ} {m : ℕ} {num : ℕ → ι} (hC : ∀ b i, ‖C b i‖ = 1)
    (hc : ∀ i : Fin n, Close (Z.K.xP i) (C a i)) (hb : ∀ b < m, ∀ i : Fin n, Close (xPt (xc b) i) (C (num b) i))
    {k : ℕ} (h : Z.fnOk xc m k = true) (h3 : 3 * Z.hi ≤ 2 ^ 34) {d : Config n} (hd : ∀ i, ‖C a i + d i‖ = 1)
    (hl : (Z.lo : ℝ) / 2 ^ 34 ≤ mass d) (hh : mass d ≤ Z.hi / 2 ^ 34) (cell : Cell C a d) :
    0 ≤ Z.K.lin k fun i => v3 (d i) := by
  rw [lin_grad]
  refine mul_nonneg (by positivity) ?_
  have m0 : 0 ≤ mass d := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 3 * (Z.hi : ℝ) ≤ 2 ^ 34 := by exact_mod_cast h3
  have h1 : √(mass d) ≤ 1 := by
    rw [Real.sqrt_le_one]
    refine hh.trans ?_
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ Z.hi := Nat.cast_nonneg _
    linarith
  have ml := mass_linear (hC a) hd
  have p : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have q : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  have ad : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have ofn : ∀ m : ℕ, Int.ofNat m = (m : ℤ) := fun _ => rfl
  unfold Cert.fnOk at h
  generalize Z.F k = f at h
  cases f with
  | free =>
    simp only [Bool.and_eq_true, Int.ble'_eq_true, p, ofn, pw_cast] at h
    obtain ⟨c0, c1⟩ := h
    have c0 : (0 : ℝ) ≤ Z.K.lc k := by exact_mod_cast c0
    have c1 : (Z.K.sqL k : ℝ) * Z.hi ≤ Z.K.lc k * Z.K.lc k * 2 ^ 34 := by exact_mod_cast c1
    rw [sqL_eq hn] at c1
    set W : Config n := Z.K.grad k
    have w0 : 0 ≤ mass W := sum_nonneg fun _ _ => sq_nonneg _
    have a1 := (abs_le.mp (dotC_le W d (Real.sqrt_nonneg _) (Real.sq_sqrt w0).ge)).1
    rw [← Real.sqrt_mul w0] at a1
    have a2 : √(mass W * mass d) ≤ Z.K.lc k / 2 ^ 34 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have a3 := mul_le_mul_of_nonneg_left hh w0
      refine a3.trans ?_
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  | low =>
    simp only [Bool.and_eq_true, Int.ble'_eq_true, q, ofn] at h
    obtain ⟨c0, c1⟩ := h
    have c1 : (23 : ℝ) - Z.lo ≤ Z.K.lc k := by exact_mod_cast c1
    refine plane_sound hn n32 hc (s := -2) (by norm_num) c0 (m := (Z.lo : ℝ) / 2 ^ 34) (by push_cast; linarith) h1 ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  | high =>
    simp only [Bool.and_eq_true, Int.ble'_eq_true, ad, ofn] at h
    obtain ⟨c0, c1⟩ := h
    have c1 : (23 : ℝ) + Z.hi ≤ Z.K.lc k := by exact_mod_cast c1
    refine plane_sound hn n32 hc (s := 2) (by norm_num) c0 (m := -((Z.hi : ℝ) / 2 ^ 34)) (by push_cast; linarith) h1 ?_
    rw [← sub_eq_add_neg, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  | cut b tau q neg =>
    simp only [Bool.and_eq_true, Int.ble'_eq_true, p, ad, pw_cast] at h
    obtain ⟨c0, c1, c2, c3, c4⟩ := h
    exact cut_sound hn n32 (hC a) hc (hC (num b)) (hb b (Nat.blt_eq.mp c0)) c1 c2 c3 c4 h1 cell

end Net
