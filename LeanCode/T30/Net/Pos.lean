module
public import T30.Net.Sum
public import T30.R5.P4

@[expose] public section

/-! Positivity of the pair polynomials on a piece, from the kernel checks, for `n` points. -/

namespace Net
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option Elab.async false
open Finset T30.Ball T30.Ball.Cert CAP CAP.BallPSD
open scoped RealInnerProductSpace
variable {n : ℕ} {K : Piece}

/-- The weights of the comparison. -/
noncomputable def Piece.wf (K : Piece) (i j : Fin n) (k : Fin 11) : ℝ := wt (CAP.slot 484 K.D.b (K.cls i j)) k

theorem pHat_near {i j : Fin n} {X d : Config n} (ci : Close (K.xP i) (X i)) (cj : Close (K.xP j) (X j)) :
    |⟪X i - X j, d i - d j⟫ - pHat (K.ptD i).x (K.ptD j).x (v3 (d i)) (v3 (d j)) / 2 ^ 34| ≤ ‖d i - d j‖ / 2 ^ 32 := by
  have n0 := norm_nonneg (d i - d j)
  rw [inner_xyz]
  simp only [PiLp.sub_apply, pHat, v3]
  have key := mul3 (x := d i 0 - d j 0) (y := d i 1 - d j 1) (z := d i 2 - d j 2)
    (a := ((2 ^ 34 * X i 0 - (K.xP i).x) - (2 ^ 34 * X j 0 - (K.xP j).x)) / 2) (b := ((2 ^ 34 * X i 1 - (K.xP i).y) - (2 ^ 34 * X j 1 - (K.xP j).y)) / 2)
    (c := ((2 ^ 34 * X i 2 - (K.xP i).z) - (2 ^ 34 * X j 2 - (K.xP j).z)) / 2)
    (by have := abs_le.mp ci.1; have := abs_le.mp cj.1; rw [abs_le]; constructor <;> linarith)
    (by have := abs_le.mp ci.2.1; have := abs_le.mp cj.2.1; rw [abs_le]; constructor <;> linarith)
    (by have := abs_le.mp ci.2.2; have := abs_le.mp cj.2.2; rw [abs_le]; constructor <;> linarith)
  have s : (|d i 0 - d j 0| + |d i 1 - d j 1| + |d i 2 - d j 2|) ≤ 2 * ‖d i - d j‖ := by
    have a := l1_sq (v3 (d i - d j))
    rw [nn_v3] at a
    change (|d i 0 - d j 0| + |d i 1 - d j 1| + |d i 2 - d j 2|) ^ 2 ≤ _ at a
    nlinarith [abs_nonneg (d i 0 - d j 0), abs_nonneg (d i 1 - d j 1), abs_nonneg (d i 2 - d j 2)]
  have key := key.trans s
  have e : (X i 0 - X j 0) * (d i 0 - d j 0) + (X i 1 - X j 1) * (d i 1 - d j 1) + (X i 2 - X j 2) * (d i 2 - d j 2) -
      ((((K.ptD i).x.x - (K.ptD j).x.x : ℤ) : ℝ) * (d i 0 - d j 0) + (((K.ptD i).x.y - (K.ptD j).x.y : ℤ) : ℝ) * (d i 1 - d j 1) +
        (((K.ptD i).x.z - (K.ptD j).x.z : ℤ) : ℝ) * (d i 2 - d j 2)) / 2 ^ 34 =
      (((2 ^ 34 * X i 0 - (K.xP i).x) - (2 ^ 34 * X j 0 - (K.xP j).x)) / 2 * (d i 0 - d j 0) + ((2 ^ 34 * X i 1 - (K.xP i).y) - (2 ^ 34 * X j 1 - (K.xP j).y)) / 2 * (d i 1 - d j 1)
        + ((2 ^ 34 * X i 2 - (K.xP i).z) - (2 ^ 34 * X j 2 - (K.xP j).z)) / 2 * (d i 2 - d j 2)) / 2 ^ 33 := by
    change _ - ((((K.xP i).x - (K.xP j).x : ℤ) : ℝ) * (d i 0 - d j 0) + (((K.xP i).y - (K.xP j).y : ℤ) : ℝ) * (d i 1 - d j 1) +
        (((K.xP i).z - (K.xP j).z : ℤ) : ℝ) * (d i 2 - d j 2)) / 2 ^ 34 = _
    push_cast
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 33), div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ 2 * ‖d i - d j‖ * 2 ^ 32 := mul_le_mul_of_nonneg_right key (by positivity)
    _ = _ := by ring

theorem pair_le {i j : Fin n} {X d : Config n} (ci : Close (K.xP i) (X i)) (cj : Close (K.xP j) (X j)) (hi : ‖X i‖ = 1) (hj : ‖X j‖ = 1)
    (hs : ‖d i‖ ^ 2 + ‖d j‖ ^ 2 ≤ 1 / 2) :
    polP (ringAr ℝ) (K.prD i j).b (K.ptD i).x (K.ptD j).x (v3 (d i)) (v3 (d j)) - 2 ^ 153 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) ≤
      2 ^ 171 * pol (K.wf i j) ⟪X i - X j, d i - d j⟫ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2) := by
  have par : ‖d i - d j‖ ^ 2 + ‖d i + d j‖ ^ 2 = 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) := by
    have := parallelogram_law_with_norm ℝ (d i) (d j); nlinarith
  have q : (((v3 (d i)).x - (v3 (d j)).x) ^ 2 + ((v3 (d i)).y - (v3 (d j)).y) ^ 2 + ((v3 (d i)).z - (v3 (d j)).z) ^ 2) = ‖d i - d j‖ ^ 2 := by
    rw [norm_xyz]; rfl
  have l : (((v3 (d i)).x + (v3 (d j)).x) ^ 2 + ((v3 (d i)).y + (v3 (d j)).y) ^ 2 + ((v3 (d i)).z + (v3 (d j)).z) ^ 2) / 2
      = ‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2 := by
    rw [show ‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2 = ‖d i + d j‖ ^ 2 / 2 by linarith, norm_xyz]; rfl
  rw [polP_eq, q, l]
  have n0 := norm_nonneg (d i - d j)
  have n1 : ‖X i - X j‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hi, hj]; norm_num)
  have hD : ‖d i - d j‖ ≤ 1 := by nlinarith [sq_nonneg ‖d i + d j‖]
  have near := pol_near (b := K.wf i j) (fun k => wt_le _ _) (p := ⟪X i - X j, d i - d j⟫)
    (p' := pHat (K.ptD i).x (K.ptD j).x (v3 (d i)) (v3 (d j)) / 2 ^ 34) (D := ‖d i - d j‖) (L := ‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2)
    (W := ‖d i‖ ^ 2 + ‖d j‖ ^ 2) n0 hD
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right n1 n0)) ?_ (by nlinarith [sq_nonneg ‖d i + d j‖]) (by linarith)
  · have := mul_le_mul_of_nonneg_left near (by positivity : (0 : ℝ) ≤ 2 ^ 171)
    refine le_trans (le_of_eq ?_) this
    rw [mul_sub]
    refine congrArg₂ _ rfl ?_
    ring
  · exact pHat_near ci cj

/-- The factor of the multiplier is nonnegative: no chord is longer than `2`. -/
theorem win_nonneg {i j : Fin n} {X d : Config n} (ci : Close (K.xP i) (X i)) (cj : Close (K.xP j) (X j)) (hs : ‖d i - d j‖ ≤ 1)
    (hh : ‖X i - X j + (d i - d j)‖ ≤ 2) :
    0 ≤ winP (ringAr ℝ) (K.prD i j).c (K.ptD i).x (K.ptD j).x (v3 (d i)) (v3 (d j)) := by
  have near := pHat_near (K := K) ci cj (d := d)
  set P := pHat (K.ptD i).x (K.ptD j).x (v3 (d i)) (v3 (d j)) with hP
  have q : (d i 0 - d j 0) ^ 2 + (d i 1 - d j 1) ^ 2 + (d i 2 - d j 2) ^ 2 = ‖d i - d j‖ ^ 2 := by
    rw [norm_xyz]; rfl
  have e : winP (ringAr ℝ) (K.prD i j).c (K.ptD i).x (K.ptD j).x (v3 (d i)) (v3 (d j)) =
      2 ^ 99 * (68719476752 / 2 ^ 34 - 2 * (P / 2 ^ 34) - ‖d i - d j‖ ^ 2) := by
    have s : ∀ a b : ℤ, intAr.sub a b = a - b := fun _ _ => rfl
    have t : ((Int.mul (Int.ofNat (K.prD i j).c) (pw 65) : ℤ) : ℝ) = 68719476752 * 2 ^ 65 := by
      rw [pw_cast, show Int.mul (Int.ofNat (K.prD i j).c) (2 ^ 65) = (68719476752 : ℤ) * 2 ^ 65 from rfl]
      push_cast; norm_num
    rw [← q, hP]
    simp only [winP, ar_add, ar_mul, ar_sub, ar_int, t, dot3, cst3, sub3, sq3, s, pHat, v3]
    simp only [pw_cast]
    push_cast
    ring
  have r := norm_add_sq_real (X i - X j) (d i - d j)
  have h2 : ‖X i - X j + (d i - d j)‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
  have a := (abs_le.mp near).2
  have b := (abs_le.mp near).1
  rw [e]
  refine mul_nonneg (by positivity) ?_
  have k1 : ‖d i - d j‖ / 2 ^ 32 ≤ 1 / 2 ^ 32 := div_le_div_of_nonneg_right hs (by positivity)
  have k2 := sq_nonneg ‖X i - X j‖
  rw [show (68719476752 : ℝ) / 2 ^ 34 = 4 + 1 / 2 ^ 30 by norm_num]
  linarith

/-! ### The linear functions -/

/-- `∑ᵢ` of the part of the function `a` at the points. -/
noncomputable def Piece.lin (K : Piece) (a : ℕ) (u : Fin n → V3 ℝ) : ℝ := K.lc a + ∑ i : Fin n, lP (ringAr ℝ) K a i (u i)
noncomputable def Piece.gin (K : Piece) (a : ℕ) (u : Fin n → V3 ℝ) : ℝ := K.gc a + ∑ i : Fin n, gP (ringAr ℝ) K a i (u i)

theorem dots3 (w a z p : ℕ) (u : V3 ℝ) : dots (ringAr ℝ) w a z [u.x, u.y, u.z] p =
    (dec w a z p : ℝ) * u.x + (dec w a z (p + 1) : ℝ) * u.y + (dec w a z (p + 2) : ℝ) * u.z := by
  simp only [dots_cons, dots_nil, ar_add, ar_mul, ar_int, add_assoc]
  ring

/-- The products of the linear functions, sorted by points. -/
theorem prod_split (K : Piece) (u : Fin n → V3 ℝ) :
    ∑ a ∈ range K.nl, K.lin a u * K.gin a u =
      ∑ a ∈ range K.nl, (K.lc a : ℝ) * K.gc a +
      ∑ i : Fin n, ∑ a ∈ range K.nl, ((K.lc a : ℝ) * gP (ringAr ℝ) K a i (u i) + K.gc a * lP (ringAr ℝ) K a i (u i)) +
      ∑ i : Fin n, sP (ringAr ℝ) K i (u i) + pairSum fun i j => qP (ringAr ℝ) K i j (u i) (u j) := by
  have q : pairSum (fun i j : Fin n => qP (ringAr ℝ) K i j (u i) (u j)) =
      ∑ a ∈ range K.nl, ((∑ i : Fin n, lP (ringAr ℝ) K a i (u i)) * (∑ i : Fin n, gP (ringAr ℝ) K a i (u i)) -
        ∑ i : Fin n, lP (ringAr ℝ) K a i (u i) * gP (ringAr ℝ) K a i (u i)) := by
    rw [show (fun i j : Fin n => qP (ringAr ℝ) K i j (u i) (u j)) = _ from funext fun i => funext fun j => qP_eq K i j (u i) (u j),
      pairSum_sum (fun a (i j : Fin n) => _)]
    refine sum_congr rfl fun a _ => ?_
    rw [← pairSum_prod]
    exact pairSum_congr fun i j _ => by ring
  have s : ∑ i : Fin n, sP (ringAr ℝ) K i (u i) = ∑ a ∈ range K.nl, ∑ i : Fin n, lP (ringAr ℝ) K a i (u i) * gP (ringAr ℝ) K a i (u i) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sP_eq K i (u i)
  rw [q, s, sum_comm (s := univ) (t := range K.nl), ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [Piece.lin, Piece.gin, sum_add_distrib, ← mul_sum, ← mul_sum]
  ring

theorem linI_eq (K : Piece) (i m : ℕ) : (K.linI i m : ℝ) = 2 ^ 137 * K.last (9 * i + m) + 2 ^ 63 * ∑ a ∈ range K.nl,
    ((K.lc a : ℝ) * dec 96 90 K.g ((3 * K.n + 1) * a + 3 * i + m) + K.gc a * dec 40 40 K.l ((3 * K.n + 1) * a + 3 * i + m)) := by
  have : K.linI i m = 2 ^ 137 * K.last (9 * i + m) + 2 ^ 63 * ∑ a ∈ range K.nl,
    (K.lc a * dec 96 90 K.g ((3 * K.n + 1) * a + 3 * i + m) + K.gc a * dec 40 40 K.l ((3 * K.n + 1) * a + 3 * i + m)) := by
    unfold Piece.linI
    rw [intAr_eq, sumN_eq, pw_cast, pw_cast]
    rfl
  rw [this]
  push_cast
  norm_num

theorem kap_eq (K : Piece) : (K.kap : ℝ) = K.c0 - 2 ^ 63 * ∑ a ∈ range K.nl, (K.lc a : ℝ) * K.gc a - 2 ^ 137 * K.last (9 * K.n) := by
  have : K.kap = K.c0 - 2 ^ 63 * ∑ a ∈ range K.nl, K.lc a * K.gc a - 2 ^ 137 * K.last (9 * K.n) := by
    unfold Piece.kap
    rw [intAr_eq, sumN_eq, pw_cast, pw_cast]
    rfl
  rw [this]
  push_cast
  norm_num

/-- The linear part of a point. -/
theorem lin_point (K : Piece) (i : ℕ) (u : V3 ℝ) :
    2 ^ 137 * ∑ m ∈ range 9, (K.last (9 * i + m) : ℝ) * fn u m +
      2 ^ 63 * ∑ a ∈ range K.nl, ((K.lc a : ℝ) * gP (ringAr ℝ) K a i u + K.gc a * lP (ringAr ℝ) K a i u) =
    2 ^ 137 * lastP (ringAr ℝ) K i u + (K.linI i 0 * u.x + K.linI i 1 * u.y + K.linI i 2 * u.z) := by
  have e : ∑ a ∈ range K.nl, ((K.lc a : ℝ) * gP (ringAr ℝ) K a i u + K.gc a * lP (ringAr ℝ) K a i u) =
      (∑ a ∈ range K.nl, ((K.lc a : ℝ) * dec 96 90 K.g ((3 * K.n + 1) * a + 3 * i + 0) + K.gc a * dec 40 40 K.l ((3 * K.n + 1) * a + 3 * i + 0))) * u.x +
      (∑ a ∈ range K.nl, ((K.lc a : ℝ) * dec 96 90 K.g ((3 * K.n + 1) * a + 3 * i + 1) + K.gc a * dec 40 40 K.l ((3 * K.n + 1) * a + 3 * i + 1))) * u.y +
      (∑ a ∈ range K.nl, ((K.lc a : ℝ) * dec 96 90 K.g ((3 * K.n + 1) * a + 3 * i + 2) + K.gc a * dec 40 40 K.l ((3 * K.n + 1) * a + 3 * i + 2))) * u.z := by
    rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    have h1 := dots3 96 90 K.g ((3 * K.n + 1) * a + 3 * i) u
    have h2 := dots3 40 40 K.l ((3 * K.n + 1) * a + 3 * i) u
    rw [show gP (ringAr ℝ) K a i u = _ from h1, show lP (ringAr ℝ) K a i u = _ from h2]
    ring
  rw [e, linI_eq, linI_eq, linI_eq, lastP_eq]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, fn, m9, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, add_zero]
  ring

/-! ### The identity -/

theorem identity (K : Piece) (hn : K.n = n) (u : Fin n → V3 ℝ) :
    let N := fun i : Fin n => nuP (ringAr ℝ) (K.ptD i).u (u i)
    let R := fun i : Fin n => relP (ringAr ℝ) (K.ptD i).x (u i)
    let C := fun i : Fin n => cross3 (ringAr ℝ) (cst3 (ringAr ℝ) (K.ptD i).x) (u i)
    pairSum (fun i j => polP (ringAr ℝ) (K.prD i j).b (K.ptD i).x (K.ptD j).x (u i) (u j)) =
      pairSum (fun i j => pairP (ringAr ℝ) K i j (u i) (u j)) + ∑ i : Fin n, oneP (ringAr ℝ) K i (u i)
        + 2 ^ 63 * (pairSum (fun i j => qP (ringAr ℝ) K i j (u i) (u j)) + ∑ i : Fin n, sP (ringAr ℝ) K i (u i))
        + 2 ^ 137 * ∑ i : Fin n, lastP (ringAr ℝ) K i (u i)
        - 2 ^ 123 * ((∑ i, N i) * ∑ i, nn (u i)) - 2 ^ 122 * ((∑ i, (C i).x) ^ 2 + (∑ i, (C i).y) ^ 2 + (∑ i, (C i).z) ^ 2)
        + 2 ^ 99 * pairSum (fun i j => sqs (ringAr ℝ) 44 (K.prD i j).y 27 9 (m9 (u i) ++ (m9 (u j) ++ p9 (u i) (u j))))
        + 2 ^ 103 * pairSum (fun i j => R i * dots (ringAr ℝ) 44 44 (K.prD i j).y (p9 (u i) (u j)) 243
            + R j * dots (ringAr ℝ) 44 44 (K.prD i j).y (p9 (u i) (u j)) 252)
        + 2 ^ 137 * (pairSum (fun i j => quad (ringAr ℝ) K.D.W (K.prD i j).k (m9 (u j)) (m9 (u i)) 0) + ∑ i : Fin n, tri (ringAr ℝ) K.D.W (K.diD i) (m9 (u i)) 0)
        + pairSum (fun i j => winP (ringAr ℝ) (K.prD i j).c (K.ptD i).x (K.ptD j).x (u i) (u j) * sigP (ringAr ℝ) (K.prD i j).y (u i) (u j))
        - 2 ^ 122 * ∑ i, R i ^ 2 + K.D.R2 * 2 ^ 107 * ∑ i, N i + K.D.la * 2 ^ 151 * ∑ i, nn (u i) := by
  intro N R C
  have z : ∀ i j : Fin n, polP (ringAr ℝ) (K.prD i j).b (K.ptD i).x (K.ptD j).x (u i) (u j) =
      pairP (ringAr ℝ) K i j (u i) (u j) + 2 ^ 63 * qP (ringAr ℝ) K i j (u i) (u j)
        + zP (ringAr ℝ) K.D.W (K.ptD i) (K.ptD j) (K.prD i j) (u i) (zero3 (ringAr ℝ))
        + zP (ringAr ℝ) K.D.W (K.ptD i) (K.ptD j) (K.prD i j) (zero3 (ringAr ℝ)) (u j)
        + (-2 ^ 123) * (N i * nn (u j) + N j * nn (u i)) + (-2 ^ 123) * dt (C i) (C j)
        + 2 ^ 99 * sqs (ringAr ℝ) 44 (K.prD i j).y 27 9 (m9 (u i) ++ (m9 (u j) ++ p9 (u i) (u j)))
        + 2 ^ 103 * (R i * dots (ringAr ℝ) 44 44 (K.prD i j).y (p9 (u i) (u j)) 243 + R j * dots (ringAr ℝ) 44 44 (K.prD i j).y (p9 (u i) (u j)) 252)
        + 2 ^ 137 * quad (ringAr ℝ) K.D.W (K.prD i j).k (m9 (u j)) (m9 (u i)) 0
        + winP (ringAr ℝ) (K.prD i j).c (K.ptD i).x (K.ptD j).x (u i) (u j) * sigP (ringAr ℝ) (K.prD i j).y (u i) (u j) := by
    intro i j
    rw [pairP_eq, hP_eq, zP_eq _ _ _ _ (u i) (u j)]
    simp only [pw_cast, sq3_nn, N, R, C, dt, dot3, ar_add, ar_mul]
    push_cast
    ring
  have o := one_split (fun i : Fin n => ptP (ringAr ℝ) K.D.W K.D.R2 K.D.la (K.ptD i) (K.diD i) (u i)) (fun i : Fin n => ownP (ringAr ℝ) K i (u i))
    (fun i j => zP (ringAr ℝ) K.D.W (K.ptD i) (K.ptD j) (K.prD i j) (u i) (zero3 (ringAr ℝ))) (fun i j => zP (ringAr ℝ) K.D.W (K.ptD i) (K.ptD j) (K.prD i j) (zero3 (ringAr ℝ)) (u j))
    (fun i => by
      rw [ownP_eq, hn, sum_range]
      rfl)
  have o' : ∑ i : Fin n, ownP (ringAr ℝ) K i (u i) = ∑ i : Fin n, oneP (ringAr ℝ) K i (u i) + 2 ^ 63 * ∑ i : Fin n, sP (ringAr ℝ) K i (u i)
      + 2 ^ 137 * ∑ i : Fin n, lastP (ringAr ℝ) K i (u i) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [oneP_eq]
    simp only [pw_cast]
    push_cast
    ring
  have p : ∑ i : Fin n, ptP (ringAr ℝ) K.D.W K.D.R2 K.D.la (K.ptD i) (K.diD i) (u i) = 2 ^ 122 * ∑ i, R i ^ 2 + 2 ^ 122 * ∑ i, nn (C i) + 2 ^ 123 * ∑ i, N i * nn (u i)
      - K.D.R2 * 2 ^ 107 * ∑ i, N i - K.D.la * 2 ^ 151 * ∑ i, nn (u i) - 2 ^ 137 * ∑ i : Fin n, tri (ringAr ℝ) K.D.W (K.diD i) (m9 (u i)) 0 := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ptP_eq]
    simp only [pw_cast, sq3_nn, N, R, C]
    push_cast
    ring
  rw [show pairSum (fun i j => polP (ringAr ℝ) (K.prD i j).b (K.ptD i).x (K.ptD j).x (u i) (u j)) = _ from pairSum_congr fun i j _ => z i j]
  simp only [pairSum_add, pairSum_mul]
  have a := pairSum_prod N fun i => nn (u i)
  rw [pairSum_add] at a
  have b := pairSum_dt C
  simp only [mul_add] at *
  linear_combination -o - p + (-2 ^ 123) * a + (-2 ^ 122) * b + o'

/-! ### The big matrix -/

variable {P : Params}

theorem cutM_eq (hn : P.n = K.ord) (hw : K.D.W = ⟨P.w, P.a⟩) (a b k : ℕ) : K.cutM a b k = cutG P K.D.rows a b k := by
  unfold Piece.cutM cutG Piece.offM; rw [hw, hn]

theorem ord_eq (K : Piece) : K.ord = 9 * K.n + cond K.chi 1 0 := rfl

theorem matrix_nonneg {cols : ℕ} (hn : K.n = n) (ho : P.n = K.ord) (hw : K.D.W = ⟨P.w, P.a⟩) (h : check P K.D.rows cols = true)
    (u : Fin n → V3 ℝ) :
    0 ≤ pairSum (fun i j => quad (ringAr ℝ) K.D.W (K.prD i j).k (m9 (u j)) (m9 (u i)) 0) + ∑ i : Fin n, tri (ringAr ℝ) K.D.W (K.diD i) (m9 (u i)) 0
      + ∑ i : Fin n, ∑ m ∈ range 9, (K.last (9 * i + m) : ℝ) * fn (u i) m + (K.last (9 * n) : ℝ) := by
  have oe := ord_eq K
  have big : 9 * n ≤ P.n := by rw [ho, oe, hn]; omega
  have hf : pairSum (fun i j => quad (ringAr ℝ) K.D.W (K.prD i j).k (m9 (u j)) (m9 (u i)) 0) + ∑ i : Fin n, tri (ringAr ℝ) K.D.W (K.diD i) (m9 (u i)) 0
      = half (fun s t => (dataEntry P K.D.rows s t : ℝ)) fun i => fn (u i) := by
    refine congrArg₂ _ (pairSum_congr fun i j hij => ?_) (sum_congr rfl fun i _ => ?_)
    · rw [quad_sum]
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      have ha := mem_range.mp ha
      have hb := mem_range.mp hb
      have hij := Fin.lt_def.mp hij
      have hj := j.isLt
      have e : dec K.D.W.w K.D.W.a ((K.prD i j).k a) b = dataEntry P K.D.rows (9 * i + a) (9 * j + b) := by
        change dec K.D.W.w K.D.W.a (K.cutM (9 * i + a) (9 * j) 9) b = _
        rw [cutM_eq ho hw, hw]
        exact dec_cut (a := 9 * i + a) (b := 9 * j) (k := 9) (t := b) h hb (by omega) (by omega)
      rw [e, add_comm (9 * (i : ℕ)), add_comm (9 * (j : ℕ))]
    · rw [tri_sum]
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      have ha := mem_range.mp ha
      have hb := mem_range.mp hb
      have hi := i.isLt
      have e : dec K.D.W.w K.D.W.a (K.diD i a) b = dataEntry P K.D.rows (9 * i + a) (9 * i + a + b) := by
        change dec K.D.W.w K.D.W.a (K.cutM (9 * i + a) (9 * i + a) (9 - a)) b = _
        rw [cutM_eq ho hw, hw]
        exact dec_cut (a := 9 * i + a) (b := 9 * i + a) (k := 9 - a) (t := b) h hb le_rfl (by omega)
      rw [e, add_comm (9 * (i : ℕ)), add_right_comm]
  rw [hf]
  rcases hc : K.chi with _ | _
  · have z : ∀ a, K.last a = 0 := fun a => by unfold Piece.last; rw [hc]; rfl
    have q := psd_zero h (n := n) (by rw [ho, oe, hc, hn]; rfl) fun i => fn (u i)
    simpa [z] using q
  · have pn : P.n = 9 * n + 1 := by rw [ho, oe, hc, hn]; rfl
    have z : ∀ a, a ≤ 9 * n → K.last a = dataEntry P K.D.rows a (9 * n) := fun a ha => by
      unfold Piece.last
      rw [hc]
      change dec K.D.W.w K.D.W.a (K.cutM a (9 * K.n) 1) 0 = _
      rw [cutM_eq ho hw, hw, hn]
      exact dec_cut (a := a) (b := 9 * n) (k := 1) (t := 0) h one_pos ha (by omega)
    have q := psd_one h pn fun i => fn (u i)
    rw [z _ le_rfl]
    refine q.trans (le_of_eq ?_)
    refine congrArg (· + _) (congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun m hm => ?_))
    rw [z _ (by have := i.isLt; have := mem_range.mp hm; omega)]

end Net
