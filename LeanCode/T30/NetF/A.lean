module
public import T30.NetF.K
public import T30.Net.Pull

@[expose] public section

/-! Soundness of the form pieces, first part: the matrix, the directions, the combinations of the planes. -/
noncomputable section
namespace Net
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option Elab.async false
open Finset T30.Ball T30.Ball.Cert CAP CAP.BallPSD
open scoped RealInnerProductSpace
variable {n : ℕ}

/-! ### The matrix -/

/-- The kernel checks of a piece without the products. -/
structure Piece.Core (K : Piece) (P : Params) (cols : ℕ) : Prop where
  ok : K.Ok
  ord : P.n = K.ord
  wd : K.D.W = ⟨P.w, P.a⟩
  mix : ∀ i < K.n, K.rowOk i = true
  one : ∀ i < K.n, K.oneOk i = true
  lin : K.linOk = true
  fin : K.endOk = true
  psd : check P K.D.rows cols = true

section
variable {K : Piece} {P : Params}

theorem Piece.Core.pair {cols : ℕ} (h : K.Core P cols) {i j : ℕ} (hij : i < j) (hj : j < K.n) : K.mixOk i j = true := by
  have e : cond (Nat.blt i j) (K.mixOk i j) true = true := allB_iff (h.mix i (hij.trans hj)) j hj
  rw [show Nat.blt i j = true from Nat.blt_eq.mpr hij, cond_true] at e
  exact e

/-- The polynomials of the pairs are above the products and the multiple of `|d|²` of the matrix. -/
theorem Piece.Core.low {cols : ℕ} (h : K.Core P cols) (hn : K.n = n) {X : Config n}
    (hC : ∀ i, ‖X i‖ = 1) (hc : ∀ i : Fin n, Close (K.xP i) (X i)) {R2 : ℝ} (h2 : R2 ≤ 1 / 3)
    (hR : R2 * 2 ^ 16 ≤ K.D.R2) (h0 : K.c0 = 0) (lz : K.lam = 0) {d : Config n} (hd : ∀ i, ‖X i + d i‖ = 1) (hg : Gauge X d)
    (m0 : 0 < mass d) (mR : mass d ≤ R2) :
    2 ^ 63 * (∑ b ∈ range K.nl, K.lin b (fun i => v3 (d i)) * K.gin b (fun i => v3 (d i))) + ((K.D.la : ℝ) - 401) * 2 ^ 151 * mass d ≤
      2 ^ 171 * polSum X K.wf d := by
  have hK := h.ok
  have n32 : n ≤ 32 := hn ▸ hK.n
  have nR : (n : ℝ) ≤ 32 := by exact_mod_cast n32
  have npos : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with c | c
    · subst c; simp [mass] at m0
    · exact c
  have nR1 : (1 : ℝ) ≤ n := by exact_mod_cast npos
  have id := identity K hn fun i => v3 (d i)
  have sp := prod_split K fun i => v3 (d i)
  have ls := (abs_le.mp (linear_small h.lin hn n32 d)).2
  rw [lz] at ls
  have ke := kap_eq K
  obtain ⟨k0, l0, _⟩ := end_sound h.fin
  have lp : 2 ^ 137 * ∑ i : Fin n, ∑ m ∈ range 9, (K.last (9 * i + m) : ℝ) * fn (v3 (d i)) m +
      2 ^ 63 * ∑ i : Fin n, ∑ a ∈ range K.nl, ((K.lc a : ℝ) * gP (ringAr ℝ) K a i (v3 (d i)) + K.gc a * lP (ringAr ℝ) K a i (v3 (d i))) =
      2 ^ 137 * ∑ i : Fin n, lastP (ringAr ℝ) K i (v3 (d i)) +
        ∑ i : Fin n, (K.linI i 0 * (v3 (d i)).x + K.linI i 1 * (v3 (d i)).y + K.linI i 2 * (v3 (d i)).z) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => lin_point K i _
  have wm : ∑ i, nn (v3 (d i)) = mass d := sum_congr rfl fun i _ => nn_v3 _
  have w1 : ∀ i, ‖d i‖ ^ 2 ≤ mass d := fun i => single_le_sum (f := fun i => ‖d i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have w3 : ∀ i, 3 * nn (v3 (d i)) ≤ 1 := fun i => by rw [nn_v3]; linarith [w1 i]
  have rl : ∀ i : Fin n, |relP (ringAr ℝ) (K.ptD i).x (v3 (d i))| ≤ 2 * l1 (v3 (d i)) := fun i => rel_le (hc i) (hC i) (hd i)
  have gs := gauge_small (x := fun i => (K.ptD i).x) hc hg
  have mn := matrix_nonneg hn h.ord h.wd h.psd fun i => v3 (d i)
  have b1 := pairSum_le (f := fun i j => -(1077 * 2 ^ 144 * (nn (v3 (d i)) + nn (v3 (d j)))))
    (g := fun i j => pairP (ringAr ℝ) K i j (v3 (d i)) (v3 (d j))) fun i j hij =>
      (abs_le.mp (mix_le hK (h.pair hij (by rw [hn]; exact j.isLt)) (by linarith [w3 i, w3 j]))).1
  have b2 := sum_le_sum (s := univ) (f := fun i : Fin n => -(101 * 2 ^ 144 * nn (v3 (d i))))
    (g := fun i : Fin n => oneP (ringAr ℝ) K i (v3 (d i))) fun i _ =>
      (abs_le.mp (one_le hK (h.one i (by rw [hn]; exact i.isLt)) (by linarith [w3 i, nn_nonneg (v3 (d i))]))).1
  have b3 := pairSum_nonneg fun i j _ => sqs_nonneg 44 (K.prD i j).y 27 9 (m9 (v3 (d i)) ++ (m9 (v3 (d j)) ++ p9 (v3 (d i)) (v3 (d j))))
  have b4 := pairSum_le (f := fun i j => -(6 * 2 ^ 43 * (nn (v3 (d i)) + nn (v3 (d j)))))
    (g := fun i j => relP (ringAr ℝ) (K.ptD i).x (v3 (d i)) * dots (ringAr ℝ) 44 44 (K.prD i j).y (p9 (v3 (d i)) (v3 (d j))) 243
            + relP (ringAr ℝ) (K.ptD j).x (v3 (d j)) * dots (ringAr ℝ) 44 44 (K.prD i j).y (p9 (v3 (d i)) (v3 (d j))) 252) fun i j _ => by
      have li := l1_le_one (w3 i)
      have lj := l1_le_one (w3 j)
      have zi := l1_nonneg (v3 (d i))
      have zj := l1_nonneg (v3 (d j))
      have si := l1_sq (v3 (d i))
      have sj := l1_sq (v3 (d j))
      have c1 := mul_le_mul (rl i) (dots_p9 (K.prD i j).y 243 (v3 (d i)) (v3 (d j))) (abs_nonneg _) (by positivity)
      have c2 := mul_le_mul (rl j) (dots_p9 (K.prD i j).y 252 (v3 (d i)) (v3 (d j))) (abs_nonneg _) (by positivity)
      rw [← abs_mul] at c1 c2
      have c1 := (abs_le.mp c1).1
      have c2 := (abs_le.mp c2).1
      have e1 : 2 * l1 (v3 (d i)) * (2 ^ 43 * (l1 (v3 (d i)) * l1 (v3 (d j)))) ≤ 6 * 2 ^ 43 * nn (v3 (d i)) := by
        have : l1 (v3 (d i)) ^ 2 * l1 (v3 (d j)) ≤ l1 (v3 (d i)) ^ 2 * 1 := mul_le_mul_of_nonneg_left lj (sq_nonneg _)
        linarith
      have e2 : 2 * l1 (v3 (d j)) * (2 ^ 43 * (l1 (v3 (d i)) * l1 (v3 (d j)))) ≤ 6 * 2 ^ 43 * nn (v3 (d j)) := by
        have : l1 (v3 (d j)) ^ 2 * l1 (v3 (d i)) ≤ l1 (v3 (d j)) ^ 2 * 1 := mul_le_mul_of_nonneg_left li (sq_nonneg _)
        linarith
      linarith
  have ww (i j : Fin n) (hij : i < j) : ‖d i‖ ^ 2 + ‖d j‖ ^ 2 ≤ mass d := by
    rw [mass, ← sum_pair hij.ne (f := fun k => ‖d k‖ ^ 2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have b9 : 0 ≤ pairSum fun i j => winP (ringAr ℝ) (K.prD i j).c (K.ptD i).x (K.ptD j).x (v3 (d i)) (v3 (d j)) *
      sigP (ringAr ℝ) (K.prD i j).y (v3 (d i)) (v3 (d j)) := by
    refine pairSum_nonneg fun i j hij => ?_
    have par := parallelogram_law_with_norm ℝ (d i) (d j)
    have hs : ‖d i - d j‖ ≤ 1 := by nlinarith [sq_nonneg ‖d i + d j‖, ww i j hij, norm_nonneg (d i - d j)]
    refine mul_nonneg (win_nonneg (hc i) (hc j) hs ?_) (sigP_nonneg ..)
    rw [show X i - X j + (d i - d j) = (X i + d i) - (X j + d j) by abel]
    exact (norm_sub_le _ _).trans (by rw [hd, hd]; norm_num)
  have b5 : ∑ i : Fin n, relP (ringAr ℝ) (K.ptD i).x (v3 (d i)) ^ 2 ≤ 12 * mass d := by
    rw [← wm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) (rl i) 2
    linarith [l1_sq (v3 (d i))]
  have n0 : 0 ≤ ∑ i : Fin n, nuP (ringAr ℝ) (K.ptD i).u (v3 (d i)) := sum_nonneg fun i _ => sqs_nonneg ..
  have b6 : 0 ≤ (∑ i : Fin n, nuP (ringAr ℝ) (K.ptD i).u (v3 (d i))) * (K.D.R2 - 2 ^ 16 * mass d) := mul_nonneg n0 (by linarith)
  have b7 := pairSum_le (f := fun i j => polP (ringAr ℝ) (K.prD i j).b (K.ptD i).x (K.ptD j).x (v3 (d i)) (v3 (d j)) + (-2 ^ 153) * (nn (v3 (d i)) + nn (v3 (d j))))
    (g := fun i j => 2 ^ 171 * pol (K.wf i j) ⟪X i - X j, d i - d j⟫ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2)) fun i j hij => by
      have := pair_le (K := K) (d := d) (hc i) (hc j) (hC i) (hC j) (by linarith [ww i j hij])
      rw [nn_v3, nn_v3]
      linarith
  have ones := pairSum_one fun i => nn (v3 (d i))
  rw [wm] at ones
  rw [pairSum_add, pairSum_mul, pairSum_mul, ones] at b7
  rw [show (fun i j : Fin n => -(1077 * 2 ^ 144 * (nn (v3 (d i)) + nn (v3 (d j))))) = fun i j => (-(1077 * 2 ^ 144)) * (nn (v3 (d i)) + nn (v3 (d j))) from
    by funext i j; ring, pairSum_mul, ones] at b1
  rw [show (fun i j : Fin n => -(6 * 2 ^ 43 * (nn (v3 (d i)) + nn (v3 (d j))))) = fun i j => (-(6 * 2 ^ 43)) * (nn (v3 (d i)) + nn (v3 (d j))) from
    by funext i j; ring, pairSum_mul, ones] at b4
  rw [show (fun i : Fin n => -(101 * 2 ^ 144 * nn (v3 (d i)))) = fun i => (-(101 * 2 ^ 144)) * nn (v3 (d i)) from by funext i; ring, ← mul_sum, wm] at b2
  have g9 : (9 : ℝ) * n * mass d ≤ 288 * mass d := mul_le_mul_of_nonneg_right (by linarith) m0.le
  have nm : ((n : ℝ) - 1) * mass d ≤ 31 * mass d := mul_le_mul_of_nonneg_right (by linarith) m0.le
  have nm0 : 0 ≤ ((n : ℝ) - 1) * mass d := mul_nonneg (by linarith) m0.le
  simp only at id gs
  rw [wm] at id
  rw [id] at b7
  rw [hn] at ke
  have h0 : (K.c0 : ℝ) = 0 := by exact_mod_cast h0
  have lz : (K.lam : ℝ) = 0 := by exact_mod_cast lz
  rw [h0] at ke
  change _ ≤ 2 ^ 171 * polSum X K.wf d at b7
  generalize ((n : ℝ) - 1) * mass d = nM at *
  push_cast at ls
  linarith

end

/-! ### The form -/

variable {Z : Cert} {W : Cells}

/-- **The form below the polynomials of the pairs**: `α |d|² ≤ ∑ P + b (⟨P₁, d⟩² + ⟨P₂, d⟩²)`. -/
theorem form_low {cols : ℕ} (h : Z.K.Core Z.P cols) (hs : Z.shapeOk = true) (hn : Z.K.n = n) {X : Config n}
    (hC : ∀ i, ‖X i‖ = 1) (hc : ∀ i : Fin n, Close (Z.K.xP i) (X i)) {R2 : ℝ} (h2 : R2 ≤ 1 / 3)
    (hR : R2 * 2 ^ 16 ≤ Z.K.D.R2) {d : Config n} (hd : ∀ i, ‖X i + d i‖ = 1) (hg : Gauge X d) (m0 : 0 < mass d) (mR : mass d ≤ R2) :
    ((Z.K.D.la : ℝ) - 401) / 2 ^ 20 * mass d ≤ polSum X Z.K.wf d +
      (Z.K.h : ℝ) / 2 ^ 40 * (dotC (Z.K.grad 0) d ^ 2 + dotC (Z.K.grad 1) d ^ 2) := by
  unfold Cert.shapeOk at hs
  simp only [Bool.and_eq_true, Int.beq'_eq] at hs
  obtain ⟨s1, s2, s3, s4⟩ := hs
  have s1 : Z.K.nl = 2 := Nat.eq_of_beq_eq_true s1
  have s3 : Z.K.lam = 0 := Nat.eq_of_beq_eq_true s3
  have s4 := fun a (ha : a < 2) => by
    have := allB_iff s4 a ha
    simp only [Bool.and_eq_true, Int.beq'_eq] at this
    exact this
  have lo := h.low hn hC hc h2 hR s2 s3 hd hg m0 mR
  have ent : ∀ a < 2, ∀ r < 3 * Z.K.n + 1, (dec 96 90 Z.K.g ((3 * Z.K.n + 1) * a + r) : ℝ) = -(Z.K.h * dec 40 40 Z.K.l ((3 * Z.K.n + 1) * a + r)) := by
    intro a ha r hr
    have := allB_iff (s4 a ha).2 r hr
    rw [Int.beq'_eq] at this
    have e : dec 96 90 Z.K.g ((3 * Z.K.n + 1) * a + r) = -((Z.K.h : ℤ) * dec 40 40 Z.K.l ((3 * Z.K.n + 1) * a + r)) := this
    rw [e]; push_cast; rfl
  have gl : ∀ a < 2, Z.K.gin a (fun i => v3 (d i)) = -(Z.K.h * Z.K.lin a (fun i => v3 (d i))) := by
    intro a ha
    have c : (Z.K.gc a : ℝ) = -(Z.K.h * Z.K.lc a) := ent a ha (3 * Z.K.n) (by omega)
    have p : ∀ i : Fin n, gP (ringAr ℝ) Z.K a i (v3 (d i)) = -(Z.K.h * lP (ringAr ℝ) Z.K a i (v3 (d i))) := by
      intro i
      have hi := i.isLt
      have h1 := dots3 96 90 Z.K.g ((3 * Z.K.n + 1) * a + 3 * i) (v3 (d i))
      rw [show gP (ringAr ℝ) Z.K a i (v3 (d i)) = _ from h1]
      have e0 := ent a ha (3 * i) (by omega)
      have e1 := ent a ha (3 * i + 1) (by omega)
      have e2 := ent a ha (3 * i + 2) (by omega)
      simp only [← add_assoc] at e1 e2
      have h2 := dots3 40 40 Z.K.l ((3 * Z.K.n + 1) * a + 3 * i) (v3 (d i))
      rw [e0, e1, e2, show lP (ringAr ℝ) Z.K a i (v3 (d i)) = _ from h2]
      ring
    rw [Piece.gin, c, sum_congr rfl fun i _ => p i, Piece.lin, sum_neg_distrib, ← mul_sum]
    ring
  have l0 : ∀ a < 2, Z.K.lin a (fun i => v3 (d i)) = 2 ^ 34 * dotC (Z.K.grad a) d := fun a ha => by
    rw [lin_grad, (s4 a ha).1]; push_cast; ring
  rw [s1, sum_range_succ, sum_range_succ, sum_range_zero, gl 0 (by norm_num), gl 1 (by norm_num), l0 0 (by norm_num), l0 1 (by norm_num)] at lo
  refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < 2 ^ 171)
  linarith

/-! ### Directions in the plane -/

/-- If `⟨uₖ, p⟩ ≤ H` for a ring of directions, then `κ |p|² ≤ H²`. -/
theorem dir_max {N : ℕ} (hN : 0 < N) {a b : ℕ → ℝ} {τ κ x y H : ℝ}
    (h1 : ∀ k < N, ∃ j < N, 0 < a k * b j - b k * a j ∧ 0 < a k * a k + b k * b k - (a k * a j + b k * b j) ∧
      a k * a k + b k * b k - (a k * a j + b k * b j) ≤ τ * (a k * b j - b k * a j))
    (h2 : ∀ k < N, ∃ j < N, 0 < -(a k * b j - b k * a j) ∧ 0 < a k * a k + b k * b k - (a k * a j + b k * b j) ∧
      a k * a k + b k * b k - (a k * a j + b k * b j) ≤ τ * -(a k * b j - b k * a j))
    (h3 : ∀ k < N, κ * (1 + τ ^ 2) ≤ a k * a k + b k * b k) (h : ∀ k < N, a k * x + b k * y ≤ H) : κ * (x ^ 2 + y ^ 2) ≤ H ^ 2 := by
  obtain ⟨k, hk, hm⟩ := exists_max_image (range N) (fun k => a k * x + b k * y) ⟨0, mem_range.mpr hN⟩
  have hk := mem_range.mp hk
  obtain ⟨i, hi, p1, p2, p3⟩ := h1 k hk
  obtain ⟨j, hj, q1, q2, q3⟩ := h2 k hk
  have mi := hm i (mem_range.mpr hi)
  have mj := hm j (mem_range.mpr hj)
  have c := h3 k hk
  have f1 := h k hk
  set f := a k * x + b k * y with hf
  set g := a k * y - b k * x with hg
  set U := a k * a k + b k * b k with hU
  set S := a k * b i - b k * a i with hS
  set T := -(a k * b j - b k * a j) with hT
  have U0 : 0 ≤ U := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have e1 : S * g ≤ (U - (a k * a i + b k * b i)) * f := by
    have := mul_le_mul_of_nonneg_left mi U0
    have i : U * (a i * x + b i * y) = (a k * a i + b k * b i) * f + S * g := by rw [hU, hf, hS, hg]; ring
    linarith
  have e2 : T * -g ≤ (U - (a k * a j + b k * b j)) * f := by
    have := mul_le_mul_of_nonneg_left mj U0
    have i : U * (a j * x + b j * y) = (a k * a j + b k * b j) * f + T * -g := by rw [hU, hf, hT, hg]; ring
    linarith
  have f0 : 0 ≤ f := by
    by_contra! c
    have g1 : g < 0 := by
      by_contra! d
      linarith [mul_nonneg p1.le d, mul_neg_of_pos_of_neg p2 c]
    linarith [mul_pos q1 (neg_pos.mpr g1), mul_neg_of_pos_of_neg q2 c]
  have g1 : g ≤ τ * f := by
    refine le_of_mul_le_mul_left ?_ p1
    have := mul_le_mul_of_nonneg_right p3 f0
    linarith
  have g2 : -g ≤ τ * f := by
    refine le_of_mul_le_mul_left ?_ q1
    have := mul_le_mul_of_nonneg_right q3 f0
    linarith
  have g3 : g ^ 2 ≤ (τ * f) ^ 2 := sq_le_sq' (by linarith) g1
  have e : U * (x ^ 2 + y ^ 2) = f ^ 2 + g ^ 2 := by rw [hU, hf, hg]; ring
  have r0 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have t0 : (0:ℝ) < 1 + τ ^ 2 := by positivity
  have fH : f ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ f0 f1 2
  refine le_of_mul_le_mul_left ?_ t0
  have := mul_le_mul_of_nonneg_right c r0
  have := mul_le_mul_of_nonneg_left fH t0.le
  linarith

theorem Cells.dirs_sound (h0 : 0 < W.nd) (h : ∀ k < W.nd, W.dirOk k = true) {x y H : ℝ}
    (hb : ∀ k < W.nd, (W.da k : ℝ) * x + W.db k * y ≤ H) : (W.ka : ℝ) * (x ^ 2 + y ^ 2) ≤ H ^ 2 := by
  have p : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have q : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  have ad : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have ofn : ∀ m : ℕ, Int.ofNat m = (m : ℤ) := fun _ => rfl
  have side : ∀ {k j : ℕ} {s : ℤ}, W.sideOk k j s = true → j < W.nd ∧ (0:ℝ) < s * ((W.da k : ℝ) * W.db j - W.db k * W.da j) ∧
      (0:ℝ) < (W.da k : ℝ) * W.da k + W.db k * W.db k - (W.da k * W.da j + W.db k * W.db j) ∧
      (W.da k : ℝ) * W.da k + W.db k * W.db k - (W.da k * W.da j + W.db k * W.db j) ≤
        (W.ta : ℝ) / 2 ^ 20 * (s * ((W.da k : ℝ) * W.db j - W.db k * W.da j)) := by
    intro k j s h
    simp only [Cells.sideOk, Bool.and_eq_true, Int.ble'_eq_true, p, q, ad, ofn, pw_cast] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h2 : (1:ℝ) ≤ s * ((W.da k : ℝ) * W.db j - W.db k * W.da j) := by exact_mod_cast h2
    have h3 : (1:ℝ) ≤ (W.da k : ℝ) * W.da k + W.db k * W.db k - (W.da k * W.da j + W.db k * W.db j) := by exact_mod_cast h3
    have h4 : ((W.da k : ℝ) * W.da k + W.db k * W.db k - (W.da k * W.da j + W.db k * W.db j)) * 2 ^ 20 ≤
        W.ta * (s * ((W.da k : ℝ) * W.db j - W.db k * W.da j)) := by exact_mod_cast h4
    refine ⟨Nat.blt_eq.mp h1, by linarith, by linarith, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact h4
  have sp := fun k hk => by
    have := h k hk
    simp only [Cells.dirOk, Bool.and_eq_true, Int.ble'_eq_true, p, ad, ofn, pw_cast] at this
    exact this
  refine dir_max h0 (a := fun k => W.da k) (b := fun k => W.db k) (τ := (W.ta : ℝ) / 2 ^ 20) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) hb
  · obtain ⟨a, b, c, e⟩ := side (sp k hk).1
    rw [Int.cast_one, one_mul] at b e
    exact ⟨_, a, b, c, e⟩
  · obtain ⟨a, b, c, e⟩ := side (sp k hk).2.1
    rw [Int.cast_neg, Int.cast_one, neg_one_mul] at b e
    exact ⟨_, a, b, c, e⟩
  · have := (sp k hk).2.2
    have : (W.ka : ℝ) * (2 ^ 40 + ((W.ta * W.ta : ℕ) : ℝ)) ≤ ((W.da k : ℝ) * W.da k + W.db k * W.db k) * 2 ^ 40 := by exact_mod_cast this
    refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < 2 ^ 40)
    refine le_trans (le_of_eq ?_) this
    push_cast
    ring

/-! ### Rows of numbers -/

/-- The coordinate `r` of a field. -/
def co (d : Config n) (r : ℕ) : ℝ := if h : r < 3 * n then d ⟨r / 3, by omega⟩ ⟨r % 3, by omega⟩ else 0

theorem co0 (d : Config n) (i : Fin n) : co d (3 * i) = d i 0 := by
  have := i.isLt
  rw [co, dif_pos (by omega), show (⟨3 * (i : ℕ) / 3, by omega⟩ : Fin n) = i from Fin.ext (show 3 * (i : ℕ) / 3 = i by omega),
    show (⟨3 * (i : ℕ) % 3, by omega⟩ : Fin 3) = 0 from Fin.ext (show 3 * (i : ℕ) % 3 = 0 by omega)]
theorem co1 (d : Config n) (i : Fin n) : co d (3 * i + 1) = d i 1 := by
  have := i.isLt
  rw [co, dif_pos (by omega), show (⟨(3 * (i : ℕ) + 1) / 3, by omega⟩ : Fin n) = i from Fin.ext (show (3 * (i : ℕ) + 1) / 3 = i by omega),
    show (⟨(3 * (i : ℕ) + 1) % 3, by omega⟩ : Fin 3) = 1 from Fin.ext (show (3 * (i : ℕ) + 1) % 3 = 1 by omega)]
theorem co2 (d : Config n) (i : Fin n) : co d (3 * i + 2) = d i 2 := by
  have := i.isLt
  rw [co, dif_pos (by omega), show (⟨(3 * (i : ℕ) + 2) / 3, by omega⟩ : Fin n) = i from Fin.ext (show (3 * (i : ℕ) + 2) / 3 = i by omega),
    show (⟨(3 * (i : ℕ) + 2) % 3, by omega⟩ : Fin 3) = 2 from Fin.ext (show (3 * (i : ℕ) + 2) % 3 = 2 by omega)]

theorem sum_three (F : ℕ → ℝ) (m : ℕ) : ∑ r ∈ range (3 * m), F r = ∑ i ∈ range m, (F (3 * i) + F (3 * i + 1) + F (3 * i + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

theorem co_mass (d : Config n) : ∑ r ∈ range (3 * n), co d r ^ 2 = mass d := by
  rw [sum_three, sum_range, mass]
  refine sum_congr rfl fun i _ => ?_
  rw [co0, co1, co2, norm_xyz]

/-- The product of a row with a field. -/
def rowDot (f : ℕ → ℤ) (d : Config n) : ℝ := ∑ r ∈ range (3 * n), (f r : ℝ) * co d r

theorem rowDot_grad {K : Piece} (hn : K.n = n) (a : ℕ) (d : Config n) :
    rowDot (fun r => dec 40 40 K.l ((3 * K.n + 1) * a + r)) d = 2 ^ 34 * dotC (K.grad a) d := by
  rw [rowDot, sum_three, sum_range, dotC, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [co0, co1, co2, Piece.grad, real_inner_smul_left, inner_xyz, vec0, vec1, vec2, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rfl

theorem rowDot_le (f : ℕ → ℤ) (d : Config n) {s : ℕ} (h : ∑ r ∈ range (3 * n), f r * f r ≤ ((s * s : ℕ) : ℤ)) :
    |rowDot f d| ≤ s * √(mass d) := by
  have m0 : 0 ≤ mass d := sum_nonneg fun _ _ => sq_nonneg _
  have cs := sum_mul_sq_le_sq_mul_sq (range (3 * n)) (fun r => (f r : ℝ)) (co d)
  rw [co_mass] at cs
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)) |> abs_le.mpr
  refine cs.trans ?_
  rw [mul_pow, Real.sq_sqrt m0]
  refine mul_le_mul_of_nonneg_right ?_ m0
  have : ((∑ r ∈ range (3 * n), f r * f r : ℤ) : ℝ) ≤ ((s * s : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  rw [pow_two]
  refine le_trans (le_of_eq (sum_congr rfl fun r _ => ?_)) this
  ring

/-! ### Combinations -/

theorem sumJ_nil (f : ℕ → ℕ → ℤ) : sumJ f [] = 0 := rfl
theorem sumJ_cons (f : ℕ → ℕ → ℤ) (p : ℕ × ℕ) (js : List (ℕ × ℕ)) : sumJ f (p :: js) = f p.1 p.2 + sumJ f js := rfl
theorem allJ_cons (f : ℕ → ℕ → Bool) (p : ℕ × ℕ) (js : List (ℕ × ℕ)) : allJ f (p :: js) = (f p.1 p.2 && allJ f js) := rfl

/-- The sum of nonnegative functions with nonnegative multipliers. -/
theorem sumJ_sound (hn : Z.K.n = n) {d : Config n} {t : ℝ}
    (hp : ∀ j < W.m, 0 ≤ ((dec 40 40 W.l ((3 * Z.K.n + 1) * j + 3 * Z.K.n) : ℤ) : ℝ) + (cond (W.P j).ball 1 0 : ℝ) * (2 ^ 33 * t) +
      rowDot (fun r => dec 40 40 W.l ((3 * Z.K.n + 1) * j + r)) d) :
    ∀ js : List (ℕ × ℕ), allJ (fun j _ => Nat.blt j W.m) js = true →
      0 ≤ ((sumJ (fun j k => (k : ℤ) * dec 40 40 W.l ((3 * Z.K.n + 1) * j + 3 * Z.K.n)) js : ℤ) : ℝ) +
        ((sumJ (fun j k => cond (W.P j).ball (k : ℤ) 0) js : ℤ) : ℝ) * (2 ^ 33 * t) +
        rowDot (fun r => sumJ (fun j k => (k : ℤ) * dec 40 40 W.l ((3 * Z.K.n + 1) * j + r)) js) d := by
  intro js
  induction js with
  | nil => intro _; simp [sumJ_nil, rowDot]
  | cons p js ih =>
    intro h
    rw [allJ_cons, Bool.and_eq_true] at h
    have a := ih h.2
    have b := mul_nonneg (Nat.cast_nonneg (α := ℝ) p.2) (hp p.1 (Nat.blt_eq.mp h.1))
    have e : rowDot (fun r => sumJ (fun j k => (k : ℤ) * dec 40 40 W.l ((3 * Z.K.n + 1) * j + r)) (p :: js)) d =
        p.2 * rowDot (fun r => dec 40 40 W.l ((3 * Z.K.n + 1) * p.1 + r)) d +
          rowDot (fun r => sumJ (fun j k => (k : ℤ) * dec 40 40 W.l ((3 * Z.K.n + 1) * j + r)) js) d := by
      unfold rowDot
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      beta_reduce
      rw [sumJ_cons]; push_cast; ring
    have c : ((cond (W.P p.1).ball (p.2 : ℤ) 0 : ℤ) : ℝ) = p.2 * (cond (W.P p.1).ball 1 0 : ℝ) := by
      cases (W.P p.1).ball <;> simp
    rw [e, sumJ_cons, sumJ_cons]
    push_cast
    rw [c]
    linarith

/-- **A combination of the planes.** -/
theorem comb_sound (hn : Z.K.n = n) {k : ℕ} (h : W.combOk Z k = true) {d : Config n}
    (hp : ∀ j < W.m, 0 ≤ ((dec 40 40 W.l ((3 * Z.K.n + 1) * j + 3 * Z.K.n) : ℤ) : ℝ) + (cond (W.P j).ball 1 0 : ℝ) * (2 ^ 33 * mass d) +
      rowDot (fun r => dec 40 40 W.l ((3 * Z.K.n + 1) * j + r)) d) :
    ((W.E k).a : ℝ) * dotC (Z.K.grad 0) d + (W.E k).b * dotC (Z.K.grad 1) d + (W.E k).g * dotC ((Z.rows W).K.grad W.m) d ≤
      ((W.E k).c0 + (W.E k).s * √(mass d)) / 2 ^ 34 + (W.E k).c1 * mass d / 2 := by
  have p : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have ofn : ∀ m : ℕ, Int.ofNat m = (m : ℤ) := fun _ => rfl
  unfold Cells.combOk at h
  simp only [Bool.and_eq_true, Int.ble'_eq_true] at h
  generalize W.E k = C at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  have t0 : 0 ≤ mass d := sum_nonneg fun _ _ => sq_nonneg _
  have S := sumJ_sound (Z := Z) hn hp C.js h1
  have h2 : ((sumJ (fun j k => (k : ℤ) * dec 40 40 W.l ((3 * Z.K.n + 1) * j + 3 * Z.K.n)) C.js : ℤ) : ℝ) ≤ C.c0 := by exact_mod_cast h2
  have h3 : ((sumJ (fun j k => cond (W.P j).ball (k : ℤ) 0) C.js : ℤ) : ℝ) ≤ C.c1 := by exact_mod_cast h3
  have h4 : ∑ r ∈ range (3 * n), W.rest Z C r * W.rest Z C r ≤ ((C.s * C.s : ℕ) : ℤ) := by
    rw [← hn]
    refine le_trans (le_of_eq ?_) h4
    rw [intAr_eq, sumN_eq]; rfl
  have R := (abs_le.mp (rowDot_le _ d h4)).2
  have e : rowDot (fun r => W.rest Z C r) d = C.a * (2 ^ 34 * dotC (Z.K.grad 0) d) + C.b * (2 ^ 34 * dotC (Z.K.grad 1) d) +
      C.g * (2 ^ 34 * dotC ((Z.rows W).K.grad W.m) d) + rowDot (fun r => sumJ (fun j k => (k : ℤ) * dec 40 40 W.l ((3 * Z.K.n + 1) * j + r)) C.js) d := by
    rw [← rowDot_grad hn, ← rowDot_grad hn, ← rowDot_grad (K := (Z.rows W).K) hn]
    unfold rowDot
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    have : W.rest Z C r = C.a * dec 40 40 Z.K.l ((3 * Z.K.n + 1) * 0 + r) + C.b * dec 40 40 Z.K.l ((3 * Z.K.n + 1) * 1 + r) +
        C.g * dec 40 40 W.l ((3 * Z.K.n + 1) * W.m + r) + sumJ (fun j k => (k : ℤ) * dec 40 40 W.l ((3 * Z.K.n + 1) * j + r)) C.js := by
      rw [mul_zero, mul_one, zero_add]; rfl
    beta_reduce
    rw [this]
    push_cast
    have l : (Z.rows W).K.l = W.l := rfl
    have m : (Z.rows W).K.n = Z.K.n := rfl
    rw [l, m]
    ring
  rw [e] at R
  have := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ 2 ^ 33 * mass d)
  refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < 2 ^ 34)
  rw [mul_add (2 ^ 34 : ℝ) (_ / _), mul_div_cancel₀ _ (by positivity)]
  linarith

end Net
