module
public import T30.Net.KC
public import T30.Net.Main
public import T30.R5.Range

@[expose] public section

/-! Soundness of the kernel checks of a centre: points, chords, energy, force, frame. -/
noncomputable section
namespace Net
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option Elab.async false
open Finset T30.Ball T30.Ball.Cert CAP
open scoped RealInnerProductSpace
variable {n : ℕ}

/-! ### Integer points -/

/-- The integer point as a vector. -/
def vec (x : V3 ℤ) : V := WithLp.toLp 2 ![(x.x : ℝ), x.y, x.z]
@[simp] theorem vec0 (x : V3 ℤ) : vec x 0 = x.x := rfl
@[simp] theorem vec1 (x : V3 ℤ) : vec x 1 = x.y := rfl
@[simp] theorem vec2 (x : V3 ℤ) : vec x 2 = x.z := rfl

theorem dI_eq (x y : V3 ℤ) : dI x y = x.x * y.x + x.y * y.y + x.z * y.z := rfl
theorem inner_vec (x y : V3 ℤ) : ⟪vec x, vec y⟫ = dI x y := by
  rw [inner_xyz, dI_eq]; push_cast; rfl
theorem norm_vec (x : V3 ℤ) : ‖vec x‖ ^ 2 = dI x x := by rw [← real_inner_self_eq_norm_sq, inner_vec]
theorem subI_eq (x y : V3 ℤ) : subI x y = ⟨x.x - y.x, x.y - y.y, x.z - y.z⟩ := rfl
theorem vec_sub (x y : V3 ℤ) : vec (subI x y) = vec x - vec y := by
  ext k; fin_cases k <;> simp [subI_eq]

theorem norm_le_of {v : V} {b c : ℝ} (h : ∀ k, |v k| ≤ b) (hc : 0 ≤ c) (hb : 3 * b ^ 2 ≤ c ^ 2) : ‖v‖ ≤ c := by
  refine (abs_le_of_sq_le_sq' ?_ hc).2
  rw [norm_xyz]
  have sq := fun k => pow_le_pow_left₀ (abs_nonneg _) (h k) 2
  simp only [sq_abs] at sq
  linarith [sq 0, sq 1, sq 2]

theorem close_norm {x : V3 ℤ} {z : V} (h : Close x z) : ‖(2:ℝ) ^ 34 • z - vec x‖ ≤ 2 := by
  refine norm_le_of (b := 1) (fun k => ?_) (by norm_num) (by norm_num)
  obtain ⟨a, b, c⟩ := h
  fin_cases k
  · simpa using a
  · simpa using b
  · simpa using c

theorem vec_le {x : V3 ℤ} {z : V} (h : Close x z) (hz : ‖z‖ = 1) : ‖vec x‖ ≤ 2 ^ 34 + 2 := by
  have := norm_sub_norm_le (vec x) ((2:ℝ) ^ 34 • z)
  rw [norm_sub_rev, norm_smul, hz] at this
  have := close_norm h
  norm_num at *
  linarith

/-- The centre with given packed coordinates: the integer points divided by their lengths. -/
def cen (xs n : ℕ) : Config n := fun i => ‖vec (xPt xs i)‖⁻¹ • vec (xPt xs i)

theorem unit_sound {xs : ℕ} (h : unitOk xs n = true) (i : Fin n) : ‖cen xs n i‖ = 1 ∧ Close (xPt xs i) (cen xs n i) := by
  have h := Nat.le_of_ble_eq_true (allB_iff h i i.isLt)
  have e : Int.sub (dI (xPt xs i) (xPt xs i)) (pw 68) = dI (xPt xs i) (xPt xs i) - 2 ^ 68 := by rw [pw_cast]; rfl
  rw [e] at h
  have h : |dI (xPt xs i) (xPt xs i) - 2 ^ 68| ≤ 34359738367 := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  have h : |‖vec (xPt xs i)‖ ^ 2 - 2 ^ 68| ≤ 34359738367 := by rw [norm_vec]; exact_mod_cast h
  have m0 := norm_nonneg (vec (xPt xs i))
  obtain ⟨a, b⟩ := abs_le.mp h
  have lo : 2 ^ 34 - 1 ≤ ‖vec (xPt xs i)‖ := (abs_le_of_sq_le_sq' (by norm_num at a ⊢; linarith) m0).2
  have hi : ‖vec (xPt xs i)‖ ≤ 2 ^ 34 + 1 := (abs_le_of_sq_le_sq' (by norm_num at b ⊢; linarith) (by norm_num)).2
  have mp : 0 < ‖vec (xPt xs i)‖ := lt_of_lt_of_le (by norm_num) lo
  have co : ∀ k, |2 ^ 34 * cen xs n i k - vec (xPt xs i) k| ≤ 1 := fun k => by
    have e : 2 ^ 34 * cen xs n i k - vec (xPt xs i) k = (2 ^ 34 - ‖vec (xPt xs i)‖) * (‖vec (xPt xs i)‖⁻¹ * vec (xPt xs i) k) := by
      rw [cen, PiLp.smul_apply, smul_eq_mul, sub_mul, ← mul_assoc ‖vec (xPt xs i)‖, mul_inv_cancel₀ mp.ne', one_mul]
    have c : |vec (xPt xs i) k| ≤ ‖vec (xPt xs i)‖ := by
      have := PiLp.norm_apply_le (vec (xPt xs i)) k
      rwa [Real.norm_eq_abs] at this
    have d : |‖vec (xPt xs i)‖⁻¹ * vec (xPt xs i) k| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr mp), ← div_eq_inv_mul, div_le_one mp]; exact c
    have f : |2 ^ 34 - ‖vec (xPt xs i)‖| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [e, abs_mul]
    exact mul_le_one₀ f (abs_nonneg _) d
  exact ⟨by rw [cen, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ mp.ne'], co 0, co 1, co 2⟩

/-! ### Chords -/

theorem chord_near {x y : V3 ℤ} {z w : V} (hx : Close x z) (hy : Close y w) : |2 ^ 34 * ‖z - w‖ - ‖vec x - vec y‖| ≤ 4 := by
  have a := abs_norm_sub_norm_le ((2:ℝ) ^ 34 • (z - w)) (vec x - vec y)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at a
  refine a.trans ?_
  rw [show (2:ℝ) ^ 34 • (z - w) - (vec x - vec y) = ((2:ℝ) ^ 34 • z - vec x) - ((2:ℝ) ^ 34 • w - vec y) by rw [smul_sub]; abel]
  exact (norm_sub_le _ _).trans (by linarith [close_norm hx, close_norm hy])

variable {Z : Cert} {C : Config n}

theorem chord_sound (hn : Z.K.n = n) (hc : ∀ i : Fin n, Close (Z.K.xP i) (C i)) {i j : Fin n} (hij : i < j)
    (h : Z.chordOk i = true) :
    Z.K.cls i j < Z.nc ∧ (Z.S (Z.K.cls i j) : ℝ) ≤ 2 ^ 30 * chord C i j ∧ 2 ^ 30 * chord C i j < Z.S (Z.K.cls i j) + 2 := by
  have e := allB_iff h j (by rw [hn]; exact j.isLt)
  rw [show Nat.blt i j = true from Nat.blt_eq.mpr hij, cond_true, frcN_eq, frcN_eq, Bool.and_eq_true, Bool.and_eq_true] at e
  obtain ⟨h1, h2, h3⟩ := e
  have h1 := Nat.blt_eq.mp h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  generalize Z.S (Z.K.cls i j) = s at *
  have near := abs_le.mp (chord_near (hc i) (hc j))
  have sq : ‖vec (Z.K.xP i) - vec (Z.K.xP j)‖ ^ 2 =
      ((Int.toNat (dI (subI (xPt Z.K.xs i) (xPt Z.K.xs j)) (subI (xPt Z.K.xs i) (xPt Z.K.xs j))) : ℕ) : ℝ) := by
    rw [← vec_sub, norm_vec]
    have p : 0 ≤ dI (subI (Z.K.xP i) (Z.K.xP j)) (subI (Z.K.xP i) (Z.K.xP j)) := by
      have := sq_nonneg ‖vec (subI (Z.K.xP i) (Z.K.xP j))‖
      rw [norm_vec] at this
      exact_mod_cast this
    have := Int.toNat_of_nonneg p
    exact_mod_cast this.symm
  generalize Int.toNat (dI (subI (xPt Z.K.xs i) (xPt Z.K.xs j)) (subI (xPt Z.K.xs i) (xPt Z.K.xs j))) = D at *
  have h2 : ((16 * s + 4 : ℕ) : ℝ) ^ 2 ≤ D := by exact_mod_cast h2
  have h3 : (D : ℝ) ≤ ((16 * s + 27 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h3
  rw [← sq] at h2 h3
  have a := (abs_le_of_sq_le_sq' h2 (norm_nonneg _)).2
  have b := (abs_le_of_sq_le_sq' h3 (by positivity)).2
  push_cast at a b
  unfold chord
  refine ⟨h1, by linarith [near.1], by linarith [near.2]⟩

/-! ### The energy -/

theorem rec_sum (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (h : ∀ j ih, f j ih = ih + g j) (m : ℕ) :
    (Nat.rec (motive := fun _ => ℕ) 0 f m : ℕ) = ∑ j ∈ range m, g j := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sum_range_succ, ← ih]; exact h m _

theorem low_eq (i : ℕ) : Z.low i = ∑ j ∈ range Z.K.n, if i < j then 2 ^ 94 / (Z.S (Z.K.cls i j) + 2) else 0 := by
  refine rec_sum _ _ (fun j ih => ?_) _
  by_cases h : i < j
  · rw [if_pos h, show Nat.blt i j = true from Nat.blt_eq.mpr h]; rfl
  · rw [if_neg h, show Nat.blt i j = false from Bool.eq_false_iff.mpr fun c => h (Nat.blt_eq.mp c)]; rfl
theorem lowSum_eq : Z.lowSum = ∑ i ∈ range Z.K.n, Z.low i := rec_sum _ _ (fun _ _ => rfl) _

theorem energy_low (hn : Z.K.n = n) (hc : ∀ i : Fin n, Close (Z.K.xP i) (C i)) (hC : Function.Injective C)
    (h : ∀ i < Z.K.n, Z.chordOk i = true) : (Z.lowSum : ℝ) ≤ 2 ^ 64 * energy C := by
  have e : (Z.lowSum : ℝ) = pairSum fun i j : Fin n => ((2 ^ 94 / (Z.S (Z.K.cls i j) + 2) : ℕ) : ℝ) := by
    rw [lowSum_eq, hn, sum_range]
    push_cast [low_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [hn, sum_range]
    refine sum_congr rfl fun j _ => ?_
    simp only [Fin.lt_def]
  rw [e, energy_pairSum, ← pairSum_mul]
  refine pairSum_le fun i j hij => ?_
  obtain ⟨_, _, b⟩ := chord_sound hn hc hij (h i (by rw [hn]; exact i.isLt))
  have pos : 0 < ‖C i - C j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hC.ne hij.ne))
  refine Nat.cast_div_le.trans ?_
  unfold chord at b
  push_cast
  rw [div_le_iff₀ (by positivity), mul_assoc, ← div_eq_inv_mul, mul_div_assoc', le_div_iff₀ pos]
  linarith

theorem energy_sound (hn : Z.K.n = n) (hc : ∀ i : Fin n, Close (Z.K.xP i) (C i)) (hC : Function.Injective C)
    (h : ∀ i < Z.K.n, Z.chordOk i = true) (he : Z.energyOk = true) {E : ℝ} (hE : 2 ^ 64 * E ≤ Z.eU) :
    (Z.K.c0 : ℝ) / 2 ^ 171 ≤ (1 + 2 * Z.T.gamma) * (energy C - E) ∧ 0 < (Z.K.c0 : ℝ) / 2 ^ 171 := by
  unfold Cert.energyOk at he
  rw [Bool.and_eq_true, Int.ble'_eq_true, Int.ble'_eq_true, pw_cast, pw_cast] at he
  obtain ⟨h1, h2⟩ := he
  have h1 : Z.K.c0 * 2 ^ 30 ≤ ((2 ^ 30 + 2 * Z.T.g : ℕ) : ℤ) * ((Z.lowSum : ℤ) - (Z.eU : ℤ)) * 2 ^ 107 := h1
  have h1 : (Z.K.c0 : ℝ) * 2 ^ 30 ≤ (2 ^ 30 + 2 * Z.T.g) * ((Z.lowSum : ℝ) - Z.eU) * 2 ^ 107 := by exact_mod_cast h1
  have h2 : (1 : ℝ) ≤ Z.K.c0 := by exact_mod_cast h2
  have L := energy_low hn hc hC h
  refine ⟨?_, by positivity⟩
  rw [div_le_iff₀ (by positivity)]
  have g0 : (0 : ℝ) ≤ 2 ^ 30 + 2 * Z.T.g := by positivity
  have := mul_le_mul_of_nonneg_left (show (Z.lowSum : ℝ) - Z.eU ≤ 2 ^ 64 * (energy C - E) by linarith) g0
  unfold Table.gamma
  have e : (1 + 2 * ((Z.T.g : ℝ) / 1073741824)) * (energy C - E) * 2 ^ 171 * 2 ^ 30 = (2 ^ 30 + 2 * Z.T.g) * (2 ^ 64 * (energy C - E)) * 2 ^ 107 := by
    ring
  have : (Z.K.c0 : ℝ) * 2 ^ 30 ≤ (1 + 2 * ((Z.T.g : ℝ) / 1073741824)) * (energy C - E) * 2 ^ 171 * 2 ^ 30 := by
    rw [e]
    exact h1.trans (mul_le_mul_of_nonneg_right this (by positivity))
  exact le_of_mul_le_mul_right this (by positivity)

/-! ### The force -/

theorem cube_near {s : ℕ} {t : ℝ} (h0 : 0 < s) (h1 : (s : ℝ) ≤ 2 ^ 30 * t) (h2 : 2 ^ 30 * t < s + 2)
    (h3 : cube s ≤ cube (s + 2) + 63) : |2 ^ 30 * t⁻¹ ^ 3 - cube s| ≤ 64 := by
  have s0 : (0 : ℝ) < s := by exact_mod_cast h0
  have t0 : 0 < t := by
    by_contra! c
    have : (2 : ℝ) ^ 30 * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) c
    linarith
  have e : 2 ^ 30 * t⁻¹ ^ 3 = 2 ^ 120 / (2 ^ 30 * t) ^ 3 := by field_simp
  have a : (2 ^ 120 : ℝ) / (2 ^ 30 * t) ^ 3 ≤ 2 ^ 120 / (s : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ s0.le h1 3)
  have b : (2 ^ 120 : ℝ) / ((s : ℝ) + 2) ^ 3 ≤ 2 ^ 120 / (2 ^ 30 * t) ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) h2.le 3)
  have c : ((cube (s + 2) : ℕ) : ℝ) ≤ 2 ^ 120 / ((s : ℝ) + 2) ^ 3 := by
    refine (Nat.cast_div_le (α := ℝ) (m := 2 ^ 120) (n := (s + 2) ^ 3)).trans (le_of_eq ?_)
    push_cast; norm_num
  have d : (2 ^ 120 : ℝ) / (s : ℝ) ^ 3 ≤ cube s + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have := (Nat.lt_div_mul_add (a := 2 ^ 120) (b := s ^ 3) (by positivity)).le
    have h : (2 ^ 120 : ℕ) ≤ (cube s + 1) * s ^ 3 := by rw [add_mul, one_mul]; exact this
    exact_mod_cast h
  have h3 : ((cube s : ℕ) : ℝ) ≤ (cube (s + 2) : ℕ) + 63 := by exact_mod_cast h3
  rw [e, abs_le]
  constructor <;> linarith

/-- The projection along `z` has norm at most that of `v - t z`. -/
theorem proj_le {z : V} (hz : ‖z‖ = 1) (v : V) (t : ℝ) : ‖v - ⟪z, v⟫ • z‖ ≤ ‖v - t • z‖ := by
  have e : ∀ u : V, ‖u - ⟪z, u⟫ • z‖ ≤ ‖u‖ := fun u => by
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    rw [norm_sub_sq_real, norm_smul, hz, real_inner_smul_right, real_inner_comm, mul_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ⟪z, u⟫]
  refine (le_of_eq ?_).trans (e (v - t • z))
  congr 1
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hz, sub_smul]
  simp

theorem pull_eq (hn : Z.K.n = n) (i : Fin n) : vec (Z.pull i) = ∑ j : Fin n, if i = j then 0 else
    ((cube (Z.S (if i < j then Z.K.cls i j else Z.K.cls j i)) : ℕ) : ℝ) • vec (Z.K.xP j) := by
  have key : ∀ m, vec (Nat.rec (motive := fun _ => V3 Int) ⟨0, 0, 0⟩ (fun j ih => cond (Nat.beq i j) ih
    (add3 intAr ih (let r := Int.ofNat (cube (Z.S (cond (Nat.blt i j) (Z.K.cls i j) (Z.K.cls j i))));
      ⟨Int.mul r (xPt Z.K.xs j).x, Int.mul r (xPt Z.K.xs j).y, Int.mul r (xPt Z.K.xs j).z⟩))) m) =
      ∑ j ∈ range m, if (i : ℕ) = j then 0 else ((cube (Z.S (if (i : ℕ) < j then Z.K.cls i j else Z.K.cls j i)) : ℕ) : ℝ) • vec (Z.K.xP j) := by
    intro m
    induction m with
    | zero => ext k; fin_cases k <;> simp [vec]
    | succ m ih =>
      rw [sum_range_succ, ← ih]
      generalize hI : (Nat.rec (motive := fun _ => V3 Int) ⟨0, 0, 0⟩ (fun j ih => cond (Nat.beq i j) ih
        (add3 intAr ih (let r := Int.ofNat (cube (Z.S (cond (Nat.blt i j) (Z.K.cls i j) (Z.K.cls j i))));
          ⟨Int.mul r (xPt Z.K.xs j).x, Int.mul r (xPt Z.K.xs j).y, Int.mul r (xPt Z.K.xs j).z⟩))) m) = I
      change vec (cond (Nat.beq i m) (Nat.rec _ _ m) (add3 intAr (Nat.rec _ _ m) _)) = _
      rw [hI]
      by_cases h : (i : ℕ) = m
      · rw [if_pos h, add_zero, show Nat.beq i m = true from Nat.beq_eq ▸ h]; rfl
      · rw [if_neg h, show Nat.beq i m = false from Bool.eq_false_iff.mpr fun c => h (Nat.eq_of_beq_eq_true c)]
        have c : (cond (Nat.blt i m) (Z.K.cls i m) (Z.K.cls m i)) = if (i : ℕ) < m then Z.K.cls i m else Z.K.cls m i := by
          by_cases h : (i : ℕ) < m
          · rw [if_pos h, show Nat.blt i m = true from Nat.blt_eq.mpr h]; rfl
          · rw [if_neg h, show Nat.blt i m = false from Bool.eq_false_iff.mpr fun c => h (Nat.blt_eq.mp c)]; rfl
        rw [← c]
        generalize cube _ = r
        have p : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
        ext k
        fin_cases k <;> simp [add3, intAr, vec, Piece.xP, xPt]
  unfold Cert.pull
  rw [key, hn, sum_range]
  simp only [Fin.ext_iff, Fin.lt_def]

theorem force_sound (hn : Z.K.n = n) (n32 : n ≤ 32) (hc : ∀ i : Fin n, Close (Z.K.xP i) (C i)) (hC : ∀ i, ‖C i‖ = 1)
    (h : ∀ i < Z.K.n, Z.chordOk i = true) (hk : ∀ k < Z.nc, Z.cubeOk k = true) (hf : ∀ i < Z.K.n, Z.forceOk i = true) :
    mass (force C) ≤ (216 / 2 ^ 24) ^ 2 := by
  have nR : (n : ℝ) ≤ 32 := by exact_mod_cast n32
  have key : ∀ i, ‖force C i‖ ≤ 36 / 2 ^ 24 := by
    intro i
    have hi : (i : ℕ) < Z.K.n := by rw [hn]; exact i.isLt
    have f := hf i hi
    unfold Cert.forceOk pullOk at f
    generalize Int.ediv (dI (Z.pull i) (xPt Z.K.xs i)) (pw 68) = t at f
    simp only [Bool.and_eq_true] at f
    obtain ⟨f0, f1, f2, f3⟩ := f
    have ab : ∀ {z : ℤ} {b : ℕ}, Nat.ble (Int.natAbs z) b = true → |(z : ℝ)| ≤ b := fun {z b} h => by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast Nat.le_of_ble_eq_true h
    have f0 := ab f0
    have f1 := ab f1
    have f2 := ab f2
    have f3 := ab f3
    have p : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
    have q : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
    have pc : ∀ k : ℕ, ((Nat.pow 2 k : ℕ) : ℝ) = 2 ^ k := fun k => by rw [show Nat.pow 2 k = 2 ^ k from rfl]; push_cast; rfl
    simp only [p, q, pc] at f0 f1 f2 f3
    push_cast at f1 f2 f3
    change |((Z.pull i).x : ℝ) - t * (Z.K.xP i).x| ≤ 2 ^ 40 at f1
    change |((Z.pull i).y : ℝ) - t * (Z.K.xP i).y| ≤ 2 ^ 40 at f2
    change |((Z.pull i).z : ℝ) - t * (Z.K.xP i).z| ≤ 2 ^ 40 at f3
    have w1 : ‖vec (Z.pull i) - (t : ℝ) • vec (Z.K.xP i)‖ ≤ 2 ^ 41 := by
      refine norm_le_of (b := 2 ^ 40) (fun k => ?_) (by norm_num) (by norm_num)
      fin_cases k
      · simpa using f1
      · simpa using f2
      · simpa using f3
    have w2 : ‖(t : ℝ) • ((2:ℝ) ^ 34 • C i - vec (Z.K.xP i))‖ ≤ 2 ^ 39 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ (2 : ℝ) ^ 38 * 2 := mul_le_mul f0 (close_norm (hc i)) (norm_nonneg _) (by norm_num)
        _ = _ := by norm_num
    let U : V := ∑ j : Fin n, ((2:ℝ) ^ 30 * ‖C i - C j‖⁻¹ ^ 3) • ((2:ℝ) ^ 34 • C j)
    have w3 : ‖U - vec (Z.pull i)‖ ≤ n * (2 ^ 40 + 2 ^ 35) := by
      rw [pull_eq hn, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      rw [show (n : ℝ) * (2 ^ 40 + 2 ^ 35) = ∑ _j : Fin n, (2 ^ 40 + 2 ^ 35 : ℝ) by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]]
      refine sum_le_sum fun j _ => ?_
      by_cases e : i = j
      · subst e; simp; positivity
      rw [if_neg e]
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ : ∃ k, k = Z.S (if i < j then Z.K.cls i j else Z.K.cls j i) ∧ 0 < k ∧ cube k ≤ 2 ^ 34 ∧
          |2 ^ 30 * ‖C i - C j‖⁻¹ ^ 3 - cube k| ≤ 64 := by
        refine ⟨_, rfl, ?_⟩
        rcases lt_or_gt_of_ne e with c | c
        · rw [if_pos c]
          obtain ⟨a, b, d⟩ := chord_sound hn hc c (h i hi)
          have z := hk _ a
          simp only [Cert.cubeOk, Bool.and_eq_true] at z
          have z2 : cube (Z.S (Z.K.cls i j)) ≤ cube (Z.S (Z.K.cls i j) + 2) + 63 := Nat.le_of_ble_eq_true z.2.1
          exact ⟨Nat.blt_eq.mp z.1, Nat.le_of_ble_eq_true z.2.2, cube_near (Nat.blt_eq.mp z.1) b d z2⟩
        · rw [if_neg c.not_gt]
          obtain ⟨a, b, d⟩ := chord_sound hn hc c (h j (by rw [hn]; exact j.isLt))
          have z := hk _ a
          simp only [Cert.cubeOk, Bool.and_eq_true] at z
          have z2 : cube (Z.S (Z.K.cls j i)) ≤ cube (Z.S (Z.K.cls j i) + 2) + 63 := Nat.le_of_ble_eq_true z.2.1
          rw [norm_sub_rev]
          exact ⟨Nat.blt_eq.mp z.1, Nat.le_of_ble_eq_true z.2.2, cube_near (Nat.blt_eq.mp z.1) b d z2⟩
      rw [← hk1]
      generalize (2:ℝ) ^ 30 * ‖C i - C j‖⁻¹ ^ 3 = r at hk4 ⊢
      rw [show r • (2:ℝ) ^ 34 • C j - ((cube k : ℕ) : ℝ) • vec (Z.K.xP j) = (r - (cube k : ℕ)) • ((2:ℝ) ^ 34 • C j) +
        ((cube k : ℕ) : ℝ) • ((2:ℝ) ^ 34 • C j - vec (Z.K.xP j)) by rw [sub_smul, smul_sub]; abel]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_smul, hC, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
        linarith
      · rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        have hk3 : ((cube k : ℕ) : ℝ) ≤ 2 ^ 34 := by exact_mod_cast hk3
        calc _ ≤ (2:ℝ) ^ 34 * 2 := mul_le_mul hk3 (close_norm (hc j)) (norm_nonneg _) (by norm_num)
          _ = _ := by norm_num
    have e : (2:ℝ) ^ 64 • force C i = U - ⟪C i, U⟫ • C i := by
      simp only [U, force, inner_sum, sum_smul, ← sum_sub_distrib, smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right, real_inner_smul_right, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 2 <;> ring
    have b := proj_le (hC i) U (t * 2 ^ 34)
    rw [← e, norm_smul, Real.norm_of_nonneg (by positivity)] at b
    have c : ‖U - ((t : ℝ) * 2 ^ 34) • C i‖ ≤ n * (2 ^ 40 + 2 ^ 35) + 2 ^ 41 + 2 ^ 39 := by
      rw [show U - ((t : ℝ) * 2 ^ 34) • C i = (U - vec (Z.pull i)) + (vec (Z.pull i) - (t : ℝ) • vec (Z.K.xP i)) -
        (t : ℝ) • ((2:ℝ) ^ 34 • C i - vec (Z.K.xP i)) by rw [smul_sub, smul_smul]; abel]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add w3 w1)) w2)
    have := mul_le_mul_of_nonneg_right nR (by positivity : (0 : ℝ) ≤ 2 ^ 40 + 2 ^ 35)
    linarith
  have : mass (force C) ≤ ∑ _i : Fin n, ((36 : ℝ) / 2 ^ 24) ^ 2 :=
    sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (key i) 2
  refine this.trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_right nR (by positivity : (0 : ℝ) ≤ ((36 : ℝ) / 2 ^ 24) ^ 2)
  norm_num at this ⊢
  linarith

end Net
