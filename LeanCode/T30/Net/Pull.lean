module
public import T30.Net.Join

@[expose] public section

/-! A centre that is not stationary. Its force is a part of the certificate: the function `b` of the piece is
`c - (1 + γ) ⟨force, d⟩`, and the product of `b` with the constant function `1` carries it. -/
noncomputable section
namespace Net
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option Elab.async false
open Finset T30.Ball T30.Ball.Cert CAP CAP.BallPSD
open scoped RealInnerProductSpace
variable {n : ℕ} {K : Piece} {P : Params}

/-! ### The kernel checks -/

/-- The vector `p - t x`, times `s`, is near `- 2⁶⁰ v`; `v` is nearly tangential. -/
noncomputable def bendOk (s : Nat) (w x v : V3 Int) (t : Int) : Bool :=
  and (Nat.ble (Int.natAbs t) (Nat.pow 2 38)) (and (Nat.ble (Int.natAbs (dI v x)) (Nat.pow 2 41))
    (and (Nat.ble (Int.natAbs (Int.add (Int.mul (Int.ofNat s) (Int.sub w.x (Int.mul t x.x))) (Int.mul (pw 60) v.x))) (Nat.pow 2 70))
      (and (Nat.ble (Int.natAbs (Int.add (Int.mul (Int.ofNat s) (Int.sub w.y (Int.mul t x.y))) (Int.mul (pw 60) v.y))) (Nat.pow 2 70))
        (Nat.ble (Int.natAbs (Int.add (Int.mul (Int.ofNat s) (Int.sub w.z (Int.mul t x.z))) (Int.mul (pw 60) v.z))) (Nat.pow 2 70)))))
noncomputable def Cert.bend (Z : Cert) (b i : Nat) : Bool :=
  bendOk (Nat.add (Nat.pow 2 30) Z.T.g) (Z.pull i) (xPt Z.K.xs i) (Z.K.lV b i) (Int.ediv (dI (Z.pull i) (xPt Z.K.xs i)) (pw 68))
/-- The function `o` is `1`, and the products of `b` and `o` have the multipliers `1/2`. -/
noncomputable def Cert.unitFn (Z : Cert) (b o : Nat) : Bool :=
  and (and (Nat.blt b o) (Nat.blt o Z.K.nl)) (and (Int.beq' (Z.K.lc o) (pw 34)) (and (Int.beq' (Z.K.sqL o) 0)
    (and (Nat.ble (Nat.pow 2 39) (CAP.slot 48 Z.K.h (Nat.add (Nat.mul Z.K.nl b) o))) (Nat.ble (Nat.pow 2 39) (CAP.slot 48 Z.K.h (Nat.add (Nat.mul Z.K.nl o) b))))))
noncomputable def Cert.gapOk (Z : Cert) (b : Nat) : Bool :=
  let c := Int.sub Z.K.c0 (Int.mul (pw 137) (Z.K.lc b))
  Int.ble' (Int.mul c (pw 30)) (Int.mul (Int.mul (Int.ofNat (Nat.add (Nat.pow 2 30) (Nat.mul 2 Z.T.g)))
    (Int.sub (Int.ofNat Z.lowSum) (Int.ofNat Z.eU))) (pw 107)) && Int.ble' 1 c

/-! ### Positivity with a lower bound of the products -/

theorem products_low (hn : K.n = n) (h : ∀ a < K.nl, K.gOk a = true) {u : Fin n → V3 ℝ} (hl : ∀ a < K.nl, 0 ≤ K.lin a u)
    {b o : ℕ} (hbo : b < o) (ho : o < K.nl) (one : K.lin o u = 2 ^ 34) (h1 : 2 ^ 39 ≤ CAP.slot 48 K.h (K.nl * b + o))
    (h2 : 2 ^ 39 ≤ CAP.slot 48 K.h (K.nl * o + b)) : 2 ^ 74 * K.lin b u ≤ ∑ a ∈ range K.nl, K.lin a u * K.gin a u := by
  have t0 : ∀ a < K.nl, ∀ c < K.nl, 0 ≤ (CAP.slot 48 K.h (K.nl * a + c) : ℝ) * K.lin c u := fun a _ c hc => mul_nonneg (Nat.cast_nonneg _) (hl c hc)
  have hb : b < K.nl := hbo.trans ho
  have low : ∀ a c, a < K.nl → c < K.nl → (CAP.slot 48 K.h (K.nl * a + c) : ℝ) * K.lin c u ≤ K.gin a u := fun a c ha hc => by
    rw [gin_eq hn (h a ha)]
    exact single_le_sum (f := fun c => (CAP.slot 48 K.h (K.nl * a + c) : ℝ) * K.lin c u) (fun c hc => t0 a ha c (mem_range.mp hc)) (mem_range.mpr hc)
  have g0 : ∀ a < K.nl, 0 ≤ K.gin a u := fun a ha => (t0 a ha a ha).trans (low a a ha ha)
  have two : ∑ a ∈ ({b, o} : Finset ℕ), K.lin a u * K.gin a u ≤ ∑ a ∈ range K.nl, K.lin a u * K.gin a u :=
    sum_le_sum_of_subset_of_nonneg (fun a ha => by
      rcases mem_insert.mp ha with e | e
      · exact mem_range.mpr (e ▸ hb)
      · exact mem_range.mpr (mem_singleton.mp e ▸ ho)) fun a ha _ => mul_nonneg (hl a (mem_range.mp ha)) (g0 a (mem_range.mp ha))
  rw [sum_pair hbo.ne] at two
  have l1 := low b o hb ho
  have l2 := low o b ho hb
  have s1 : (2 ^ 39 : ℝ) ≤ CAP.slot 48 K.h (K.nl * b + o) := by exact_mod_cast h1
  have s2 : (2 ^ 39 : ℝ) ≤ CAP.slot 48 K.h (K.nl * o + b) := by exact_mod_cast h2
  have b0 := hl b hb
  rw [one] at l1 two
  have m1 : K.lin b u * (2 ^ 39 * 2 ^ 34) ≤ K.lin b u * K.gin b u :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right s1 (by positivity)).trans l1) b0
  have m2 : 2 ^ 39 * K.lin b u ≤ K.gin o u := (mul_le_mul_of_nonneg_right s2 b0).trans l2
  linarith

/-- `Piece.Checks.pos` with a lower bound `e` of the products. -/
theorem Piece.Checks.pos_low {cols : ℕ} (h : K.Checks P cols) (hn : K.n = n) {ι : Type} {C : ι → Config n} {a : ι}
    (hC : ∀ i, ‖C a i‖ = 1) (hc : ∀ i : Fin n, Close (K.xP i) (C a i)) {lo R2 c0 μ : ℝ} (h2 : R2 ≤ 1 / 3)
    (hR : R2 * 2 ^ 16 ≤ K.D.R2) (h0 : (K.c0 : ℝ) ≤ 2 ^ 171 * c0) (hμ : 2 ^ 171 * μ ≤ K.nu)
    (hl : ∀ d : Config n, (∀ i, ‖C a i + d i‖ = 1) → 0 < mass d → lo ≤ mass d → mass d ≤ R2 → Cell C a d →
      ∀ b < K.nl, 0 ≤ K.lin b fun i => v3 (d i)) :
    ∀ d : Config n, (∀ i, ‖C a i + d i‖ = 1) → Gauge (C a) d → 0 < mass d → lo ≤ mass d → mass d ≤ R2 → Cell C a d → ∀ e : ℝ,
      (e ≤ ∑ b ∈ range K.nl, K.lin b (fun i => v3 (d i)) * K.gin b (fun i => v3 (d i))) → 2 ^ 63 * e + 2 ^ 171 * (μ * √(mass d)) < 2 ^ 171 * (polSum (C a) K.wf d + c0) := by
  intro d hd hg m0 ml mR cell e pn
  set X := C a with hXdef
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
  have ke := kap_eq K
  obtain ⟨k0, l0, kq⟩ := end_sound h.fin
  have am := amgm (s := √(mass d)) k0 (mul_nonneg (sub_nonneg.mpr l0) (by positivity)) kq
  rw [Real.sq_sqrt m0.le] at am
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
  have ns := mul_le_mul_of_nonneg_right hμ (Real.sqrt_nonneg (mass d))
  simp only at id gs
  rw [wm] at id
  rw [id] at b7
  rw [hn] at ke
  change _ ≤ 2 ^ 171 * polSum X K.wf d at b7
  generalize ((n : ℝ) - 1) * mass d = nM at *
  linarith

/-! ### The force and the energy -/

variable {Z : Cert} {C : Config n}

/-- The function `b` has the gradient `- (1 + γ) force`, up to a small error. -/
theorem bend_sound (hn : Z.K.n = n) (n32 : n ≤ 32) (hc : ∀ i : Fin n, Close (Z.K.xP i) (C i)) (hC : ∀ i, ‖C i‖ = 1)
    (h : ∀ i < Z.K.n, Z.chordOk i = true) (hk : ∀ k < Z.nc, Z.cubeOk k = true) {b : ℕ} (hf : ∀ i < Z.K.n, Z.bend b i = true) :
    mass ((1 + Z.T.gamma) • force C + Z.K.grad b) ≤ ((1 + Z.T.gamma) * (216 / 2 ^ 24)) ^ 2 := by
  have nR : (n : ℝ) ≤ 32 := by exact_mod_cast n32
  have key : ∀ i, ‖((1 + Z.T.gamma) • force C + Z.K.grad b : Config n) i‖ ≤ (1 + Z.T.gamma) * (36 / 2 ^ 24) := by
    intro i
    have hi : (i : ℕ) < Z.K.n := by rw [hn]; exact i.isLt
    have f := hf i hi
    unfold Cert.bend bendOk at f
    generalize Int.ediv (dI (Z.pull i) (xPt Z.K.xs i)) (pw 68) = t at f
    simp only [Bool.and_eq_true] at f
    obtain ⟨f0, fv, f1, f2, f3⟩ := f
    have ab : ∀ {z : ℤ} {b : ℕ}, Nat.ble (Int.natAbs z) b = true → |(z : ℝ)| ≤ b := fun {z b} h => by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast Nat.le_of_ble_eq_true h
    have f0 := ab f0
    have fv := ab fv
    have f1 := ab f1
    have f2 := ab f2
    have f3 := ab f3
    have p : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
    have q : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
    have ad : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
    have ofn : ∀ m : ℕ, Int.ofNat m = (m : ℤ) := fun _ => rfl
    have na : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
    have np : ∀ a b : ℕ, Nat.pow a b = a ^ b := fun _ _ => rfl
    simp only [p, q, ad, ofn, na, np, pw_cast] at f0 fv f1 f2 f3
    push_cast at f0 fv f1 f2 f3
    set s : ℝ := 2 ^ 30 + Z.T.g with hs
    have f0 : |(t : ℝ)| ≤ 2 ^ 38 := by norm_num at f0 ⊢; exact f0
    have f1 : |s * (((Z.pull i).x : ℝ) - t * (Z.K.xP i).x) + 2 ^ 60 * (Z.K.lV b i).x| ≤ 2 ^ 70 := by rw [hs]; norm_num at f1 ⊢; exact f1
    have f2 : |s * (((Z.pull i).y : ℝ) - t * (Z.K.xP i).y) + 2 ^ 60 * (Z.K.lV b i).y| ≤ 2 ^ 70 := by rw [hs]; norm_num at f2 ⊢; exact f2
    have f3 : |s * (((Z.pull i).z : ℝ) - t * (Z.K.xP i).z) + 2 ^ 60 * (Z.K.lV b i).z| ≤ 2 ^ 70 := by rw [hs]; norm_num at f3 ⊢; exact f3
    have s1 : (2 : ℝ) ^ 30 ≤ s := by have : (0 : ℝ) ≤ Z.T.g := Nat.cast_nonneg _; linarith
    have s0 : 0 ≤ s := le_trans (by positivity) s1
    have w1 : ‖s • (vec (Z.pull i) - (t : ℝ) • vec (Z.K.xP i)) + (2:ℝ) ^ 60 • vec (Z.K.lV b i)‖ ≤ 2 ^ 71 := by
      refine norm_le_of (b := 2 ^ 70) (fun k => ?_) (by norm_num) (by norm_num)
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
    -- the vector `v` is nearly tangential
    have v1 : ‖vec (Z.K.lV b i)‖ ≤ 2 ^ 40 := by
      have d : ∀ j, |((dec 40 40 Z.K.l j : ℤ) : ℝ)| ≤ 2 ^ 39 := fun j => by
        have := dec_le (w := 40) (a := 40) (z := Z.K.l) (i := j) (by norm_num)
        exact_mod_cast this
      refine norm_le_of (b := 2 ^ 39) (fun k => ?_) (by norm_num) (by norm_num)
      fin_cases k
      · exact d _
      · exact d _
      · exact d _
    have v2 : |⟪C i, vec (Z.K.lV b i)⟫| ≤ 2 ^ 8 := by
      have a : (2 : ℝ) ^ 34 * ⟪C i, vec (Z.K.lV b i)⟫ = ((dI (Z.K.lV b i) (Z.K.xP i) : ℤ) : ℝ) + ⟪(2:ℝ) ^ 34 • C i - vec (Z.K.xP i), vec (Z.K.lV b i)⟫ := by
        rw [inner_sub_left, real_inner_smul_left, inner_xyz (vec (Z.K.xP i))]
        simp only [vec0, vec1, vec2, dI, dot3, intAr]
        push_cast [p, ad]
        ring
      have c : |⟪(2:ℝ) ^ 34 • C i - vec (Z.K.xP i), vec (Z.K.lV b i)⟫| ≤ 2 * 2 ^ 40 :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (close_norm (hc i)) v1 (norm_nonneg _) (by norm_num))
      have fv : |((dI (Z.K.lV b i) (Z.K.xP i) : ℤ) : ℝ)| ≤ 2 ^ 41 := by norm_num at fv ⊢; exact fv
      have e : |(2 : ℝ) ^ 34 * ⟪C i, vec (Z.K.lV b i)⟫| ≤ 2 ^ 41 + 2 * 2 ^ 40 := by
        rw [a]; exact (abs_add_le _ _).trans (add_le_add fv c)
      rw [abs_mul, abs_of_pos (by positivity)] at e
      refine le_of_mul_le_mul_left (e.trans (le_of_eq ?_)) (by positivity : (0:ℝ) < 2 ^ 34)
      norm_num
    set v := vec (Z.K.lV b i) with hv
    -- the projection of `W` is the force and the tangential part of `v`
    set W : V := s • U + (2:ℝ) ^ 60 • v with hW
    have pr : (s * 2 ^ 64) • force C i + (2:ℝ) ^ 60 • v = (W - ⟪C i, W⟫ • C i) + (2 ^ 60 * ⟪C i, v⟫) • C i := by
      rw [mul_smul, e, hW, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      module
    have c := proj_le (hC i) W (s * (t * 2 ^ 34))
    have c1 : ‖W - (s * ((t : ℝ) * 2 ^ 34)) • C i‖ ≤ s * (n * (2 ^ 40 + 2 ^ 35)) + 2 ^ 71 + s * 2 ^ 39 := by
      rw [show W - (s * ((t : ℝ) * 2 ^ 34)) • C i = s • (U - vec (Z.pull i)) +
          (s • (vec (Z.pull i) - (t : ℝ) • vec (Z.K.xP i)) + (2:ℝ) ^ 60 • v) - s • ((t : ℝ) • ((2:ℝ) ^ 34 • C i - vec (Z.K.xP i))) by
        rw [hW]; module]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ w1)) ?_)
      · rw [norm_smul, Real.norm_of_nonneg s0]; exact mul_le_mul_of_nonneg_left w3 s0
      · rw [norm_smul, Real.norm_of_nonneg s0]; exact mul_le_mul_of_nonneg_left w2 s0
    have c2 : ‖((2:ℝ) ^ 60 * ⟪C i, v⟫) • C i‖ ≤ 2 ^ 68 := by
      rw [norm_smul, hC, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left v2 (by positivity)).trans (le_of_eq (by norm_num))
    have tot : ‖(s * 2 ^ 64) • force C i + (2:ℝ) ^ 60 • v‖ ≤ s * (36 * 2 ^ 40) := by
      rw [pr]
      refine (norm_add_le _ _).trans ((add_le_add (c.trans c1) c2).trans ?_)
      have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right nR (by positivity : (0 : ℝ) ≤ 2 ^ 40 + 2 ^ 35)) s0
      have a2 := mul_le_mul_of_nonneg_right s1 (by positivity : (0 : ℝ) ≤ 2 ^ 41 + 2 ^ 38)
      linarith
    have sc : ((1 + Z.T.gamma) • force C + Z.K.grad b : Config n) i = ((2:ℝ) ^ 94)⁻¹ • ((s * 2 ^ 64) • force C i + (2:ℝ) ^ 60 • v) := by
      rw [Pi.add_apply, Pi.smul_apply, Piece.grad, ← hv, smul_add, smul_smul, smul_smul]
      have t1 : (1 + Z.T.gamma) = ((2:ℝ) ^ 94)⁻¹ * (s * 2 ^ 64) := by rw [hs]; unfold Table.gamma; ring
      have t2 : ((2:ℝ) ^ 34)⁻¹ = ((2:ℝ) ^ 94)⁻¹ * 2 ^ 60 := by norm_num
      rw [← t1, ← t2]
    rw [sc, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left tot (by positivity)).trans (le_of_eq ?_)
    rw [hs]; unfold Table.gamma; ring
  have g0 : 0 ≤ 1 + Z.T.gamma := by unfold Table.gamma; positivity
  have : mass ((1 + Z.T.gamma) • force C + Z.K.grad b) ≤ ∑ _i : Fin n, ((1 + Z.T.gamma) * (36 / 2 ^ 24)) ^ 2 :=
    sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (key i) 2
  refine this.trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have := mul_le_mul_of_nonneg_right nR (by positivity : (0 : ℝ) ≤ ((36 : ℝ) / 2 ^ 24) ^ 2)
  norm_num at this ⊢
  linarith

/-- The energy gap and the constant of the function `b`. -/
theorem gap_sound (hn : Z.K.n = n) (hc : ∀ i : Fin n, Close (Z.K.xP i) (C i)) (hC : Function.Injective C)
    (h : ∀ i < Z.K.n, Z.chordOk i = true) {b : ℕ} (he : Z.gapOk b = true) {E : ℝ} (hE : 2 ^ 64 * E ≤ Z.eU) :
    (Z.K.c0 : ℝ) / 2 ^ 171 - Z.K.lc b / 2 ^ 34 ≤ (1 + 2 * Z.T.gamma) * (energy C - E) ∧ 0 < (Z.K.c0 : ℝ) / 2 ^ 171 - Z.K.lc b / 2 ^ 34 := by
  unfold Cert.gapOk at he
  simp only [Bool.and_eq_true, Int.ble'_eq_true, pw_cast] at he
  obtain ⟨h1, h2⟩ := he
  have h1 : (Z.K.c0 - 2 ^ 137 * Z.K.lc b) * 2 ^ 30 ≤ ((2 ^ 30 + 2 * Z.T.g : ℕ) : ℤ) * ((Z.lowSum : ℤ) - (Z.eU : ℤ)) * 2 ^ 107 := h1
  have h1 : ((Z.K.c0 : ℝ) - 2 ^ 137 * Z.K.lc b) * 2 ^ 30 ≤ (2 ^ 30 + 2 * Z.T.g) * ((Z.lowSum : ℝ) - Z.eU) * 2 ^ 107 := by exact_mod_cast h1
  have h2 : (1 : ℤ) ≤ Z.K.c0 - 2 ^ 137 * Z.K.lc b := h2
  have h2 : (1 : ℝ) ≤ Z.K.c0 - 2 ^ 137 * Z.K.lc b := by exact_mod_cast h2
  have L := energy_low hn hc hC h
  have e : (Z.K.c0 : ℝ) / 2 ^ 171 - Z.K.lc b / 2 ^ 34 = (Z.K.c0 - 2 ^ 137 * Z.K.lc b) / 2 ^ 171 := by ring
  rw [e]
  refine ⟨?_, div_pos (by linarith) (by positivity)⟩
  rw [div_le_iff₀ (by positivity)]
  have g0 : (0 : ℝ) ≤ 2 ^ 30 + 2 * Z.T.g := by positivity
  have := mul_le_mul_of_nonneg_left (show (Z.lowSum : ℝ) - Z.eU ≤ 2 ^ 64 * (energy C - E) by linarith) g0
  unfold Table.gamma
  have : ((Z.K.c0 : ℝ) - 2 ^ 137 * Z.K.lc b) * 2 ^ 30 ≤ (1 + 2 * ((Z.T.g : ℝ) / 1073741824)) * (energy C - E) * 2 ^ 171 * 2 ^ 30 := by
    refine h1.trans ((mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_))
    ring
  exact le_of_mul_le_mul_right this (by positivity)

theorem unitFn_sound (hn : Z.K.n = n) {b o : ℕ} (h : Z.unitFn b o = true) : b < o ∧ o < Z.K.nl ∧
    2 ^ 39 ≤ CAP.slot 48 Z.K.h (Z.K.nl * b + o) ∧ 2 ^ 39 ≤ CAP.slot 48 Z.K.h (Z.K.nl * o + b) ∧
    ∀ d : Config n, (Z.K.lin o fun i => v3 (d i)) = 2 ^ 34 := by
  unfold Cert.unitFn at h
  simp only [Bool.and_eq_true, Int.beq'_eq, pw_cast] at h
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := h
  refine ⟨Nat.blt_eq.mp h1, Nat.blt_eq.mp h2, Nat.le_of_ble_eq_true h5, Nat.le_of_ble_eq_true h6, fun d => ?_⟩
  have m0 : mass (Z.K.grad o : Config n) = 0 := by
    have := sqL_eq (Z := Z) hn o
    rw [h4] at this
    have : (2 : ℝ) ^ 68 * mass (Z.K.grad o : Config n) = 0 := by rw [← this]; norm_num
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have w := (abs_nonpos_iff.mp ((dotC_le (Z.K.grad o) d le_rfl (by rw [m0]; norm_num)).trans (le_of_eq (zero_mul _))))
  rw [lin_grad, h3, w]
  push_cast
  norm_num

/-- All kernel checks of an interval around a centre that is not stationary. The function `b` carries the force, `o` is `1`. -/
structure Cert.Pulls (Z : Cert) (xc : ℕ → ℕ) (m b o : ℕ) : Prop where
  size : Z.sizeOk = true
  mix : ∀ i < Z.K.n, Z.K.rowOk i = true
  one : ∀ i < Z.K.n, Z.K.oneOk i = true
  lin : Z.K.linOk = true
  fin : Z.K.endOk = true
  mul : ∀ a < Z.K.nl, Z.K.gOk a = true
  psd : check Z.P Z.K.D.rows Z.cols = true
  chord : ∀ i < Z.K.n, Z.chordOk i = true
  cls : ∀ k < Z.nc, Z.classOk k = true
  fns : ∀ a < Z.K.nl, Z.fnOk xc m a = true
  still : Z.still = false
  cube : ∀ k < Z.nc, Z.cubeOk k = true
  bend : ∀ i < Z.K.n, Z.bend b i = true
  nu : Z.nuOk = true
  gap : Z.gapOk b = true
  unit : Z.unitFn b o = true

theorem Cert.Pulls.piece {xc : ℕ → ℕ} {m b o : ℕ} (h : Z.Pulls xc m b o) :
    Z.K.Checks Z.P Z.cols ∧ 3 * Z.hi ≤ 2 ^ 34 ∧ (Z.hi : ℤ) ≤ Z.K.D.R2 * 2 ^ 18 ∧ Z.T.V = Z.hi * 2 ^ 51 ∧ Z.T.g ≤ 1073741824 := by
  have s := h.size
  simp only [Cert.sizeOk, Bool.and_eq_true] at s
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := s
  have b : ∀ {a b : ℕ}, Nat.beq a b = true → a = b := Nat.eq_of_beq_eq_true
  have l : ∀ {a b : ℕ}, Nat.ble a b = true → a ≤ b := Nat.le_of_ble_eq_true
  have ab : ∀ {z : ℤ}, Int.natAbs z ≤ 2 ^ 20 → |z| ≤ 2 ^ 20 := fun {z} h => by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  rw [Int.ble'_eq_true, pw_cast] at s11
  refine ⟨⟨⟨⟨l s1, l s2, ab (l s3), ab (l s4)⟩, l s5, l s6⟩, b s7, ?_, h.mix, h.one, h.lin, h.fin, h.mul, h.psd⟩, l s10, s11, b s12, l s13⟩
  have := b s8
  have := b s9
  cases hW : Z.K.D.W
  simp_all

variable {ι : Type} {C : ι → Config n} {a : ι} {X : Config n}

/-- **An interval cleared by its certificate**, for a centre with a force. -/
theorem Cert.Pulls.clear {xc : ℕ → ℕ} {m b o : ℕ} (h : Z.Pulls xc m b o) (hn : Z.K.n = n) {num : ℕ → ι} (hC : ∀ b i, ‖C b i‖ = 1)
    (hc : ∀ i : Fin n, Close (Z.K.xP i) (C a i)) (hb : ∀ b < m, ∀ i : Fin n, Close (xPt (xc b) i) (C (num b) i))
    (hE : 2 ^ 64 * energy X ≤ Z.eU) :
    Clear X C (Z.sep / 10 ^ 11) a (Z.lo / 2 ^ 34) (Z.hi / 2 ^ 34) := by
  obtain ⟨hp, h3, hR, hV, hg⟩ := h.piece
  have n32 : n ≤ 32 := hn ▸ hp.ok.n
  have rad : Z.T.radius = Z.hi / 2 ^ 34 := by
    unfold Table.radius; rw [hV]; push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  have h3' : 3 * (Z.hi : ℝ) ≤ 2 ^ 34 := by exact_mod_cast h3
  have g0 : 0 ≤ Z.T.gamma := by unfold Table.gamma; positivity
  have slots : ∀ i j : Fin n, i < j → SlotOK Z.T.gamma (Z.hi / 2 ^ 34) (Z.K.wf i j) (T30.Ball.chord (C a) i j) (Z.sep / 10 ^ 11) 2 := by
    intro i j hij
    obtain ⟨k1, k2, k3⟩ := chord_sound hn hc hij (h.chord i (by rw [hn]; exact i.isLt))
    have c := h.cls _ k1
    simp only [Cert.classOk, Bool.and_eq_true] at c
    obtain ⟨c1, c2, c3, c4⟩ := c
    have c1 := Nat.eq_of_beq_eq_true c1
    have c2 : ((Z.T.row (Z.K.cls i j)).lo : ℝ) ≤ Z.sep := by exact_mod_cast Nat.le_of_ble_eq_true c2
    have c3 := Nat.eq_of_beq_eq_true c3
    rw [← c1] at k2 k3
    have q := scalar_sound c4 hg (by rw [hV]; calc Z.hi * 2 ^ 51 ≤ 2 ^ 33 * 2 ^ 51 := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ 84 := by norm_num) k2 k3
    rw [rad, c3] at q
    intro r q' L hr lo hi
    refine q r q' L hr ((div_le_div_of_nonneg_right c2 (by positivity)).trans lo) (hi.trans (le_of_eq ?_))
    norm_num
  have R2 : (Z.hi : ℝ) / 2 ^ 34 * 2 ^ 16 ≤ Z.K.D.R2 := by
    have : (Z.hi : ℝ) ≤ Z.K.D.R2 * 2 ^ 18 := by exact_mod_cast hR
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have R3 : (Z.hi : ℝ) / 2 ^ 34 ≤ 1 / 3 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have fns : ∀ d : Config n, (∀ i, ‖C a i + d i‖ = 1) → 0 < mass d → (Z.lo : ℝ) / 2 ^ 34 ≤ mass d → mass d ≤ Z.hi / 2 ^ 34 → Cell C a d →
      ∀ b < Z.K.nl, 0 ≤ Z.K.lin b fun i => v3 (d i) := fun d hd _ hl hh cell b hb' =>
    fn_sound hn n32 hC hc hb (h.fns b hb') h3 hd hl hh cell
  have c0 : (Z.K.c0 : ℝ) ≤ 2 ^ 171 * (Z.K.c0 / 2 ^ 171) := (mul_div_cancel₀ _ (by positivity)).ge
  have nu0 : (0 : ℝ) ≤ Z.K.nu := Nat.cast_nonneg _
  obtain ⟨u1, u2, u3, u4, u5⟩ := unitFn_sound hn h.unit
  obtain ⟨e1, e2⟩ := gap_sound hn hc (inj_of_chord hn hc h.chord h.cube) h.chord h.gap hE
  have B := bend_sound hn n32 hc (hC a) h.chord h.cube h.bend
  have m3 : 216 * 2 ^ 117 * (2 ^ 30 + Z.T.g) ≤ Z.K.nu := Nat.le_of_ble_eq_true h.nu
  have m3 : (216 * 2 ^ 117 * (2 ^ 30 + Z.T.g) : ℝ) ≤ Z.K.nu := by exact_mod_cast m3
  have hμ : (2:ℝ) ^ 171 * ((1 + Z.T.gamma) * (216 / 2 ^ 24)) ≤ Z.K.nu := by
    refine le_trans (le_of_eq ?_) m3
    unfold Table.gamma
    ring
  intro Y rv hl hh
  have g1 : 0 < 1 + 2 * Z.T.gamma := by linarith
  rcases (sum_nonneg fun _ _ => sq_nonneg _ : 0 ≤ mass (Y - C a)).eq_or_lt with h0 | hp0
  · have e : Y = C a := funext fun i => by
      have e := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h0.symm i (mem_univ i)
      exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (two_ne_zero)).mp e))
    have := rv.low
    rw [e] at this
    nlinarith
  · have up := polSum_upper (hC a) rv.adm rv.stat hh rv.far Z.K.wf slots
    have ds : ∀ i, ‖C a i + (Y - C a) i‖ = 1 := fun i => by rw [Pi.sub_apply, add_sub_cancel]; exact rv.adm.2 i
    have cell : Cell C a (Y - C a) := fun b τ Q => by rw [sub_sub_sub_cancel_right]; exact rv.near b τ Q
    have pl := products_low hn h.mul (fns (Y - C a) ds hp0 hl hh cell) u1 u2 (u5 _) u3 u4
    have low := hp.pos_low hn (hC a) hc R3 R2 c0 hμ fns (Y - C a) ds rv.gauge hp0 hl hh cell _ pl
    rw [lin_grad] at low
    have f := (abs_le.mp (dotC_le _ (Y - C a) (by positivity) B)).1
    have sp : dotC ((1 + Z.T.gamma) • force (C a) + Z.K.grad b) (Y - C a) =
        (1 + Z.T.gamma) * dotC (force (C a)) (Y - C a) + dotC (Z.K.grad b) (Y - C a) := by
      unfold dotC
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left]
    rw [sp] at f
    have en := mul_le_mul_of_nonneg_left rv.low g1.le
    have low' : (Z.K.lc b : ℝ) / 2 ^ 34 + dotC (Z.K.grad b) (Y - C a) + (1 + Z.T.gamma) * (216 / 2 ^ 24) * √(mass (Y - C a)) <
        polSum (C a) Z.K.wf (Y - C a) + Z.K.c0 / 2 ^ 171 := by
      refine lt_of_mul_lt_mul_left (a := (2:ℝ) ^ 171) (lt_of_le_of_lt (le_of_eq ?_) low) (by positivity)
      ring
    exfalso
    linarith

variable {xc : ℕ → ℕ} {m al eU : ℕ}

/-- A passed certificate of a centre with a force clears its interval in the net. -/
theorem Cert.Pulls.at {b o : ℕ} (h : Z.Pulls xc (m + 1) b o) (r : Ref (xc 0) eU X) (f : Frames n m xc al) (hn : Z.K.n = n)
    (a : Fin (m + 1)) (hx : Z.K.xs = xc a) (he : eU ≤ Z.eU) :
    Clear X (centres X xc) (Z.sep / 10 ^ 11) a (Z.lo / 2 ^ 34) (Z.hi / 2 ^ 34) := by
  have num : ∀ b < m + 1, ((Fin.ofNat (m + 1) b : Fin (m + 1)) : ℕ) = b := fun b hb => Nat.mod_eq_of_lt hb
  refine h.clear hn (num := fun b => Fin.ofNat (m + 1) b) (fun b i => (centres_close r f b i).1) (fun i => ?_) (fun b hb i => ?_) ?_
  · have := (centres_close r f a i).2
    rw [← hx] at this
    exact this
  · have := (centres_close r f (Fin.ofNat (m + 1) b) i).2
    rwa [num b hb] at this
  · exact r.low.trans (by exact_mod_cast he)

/-! ### A sharper bound of the frame -/

/-- The frame `∑ᵢ xᵢ xᵢᵀ - al / 2²⁰` is positive, by its leading minors. -/
noncomputable def frameDet (xs n al : Nat) : Bool :=
  let e := fun f g : V3 Int → Int => sumN intAr (fun i => Int.mul (f (xPt xs i)) (g (xPt xs i))) n
  let b := Int.ofNat (Nat.add (Nat.mul al (Nat.pow 2 48)) (Nat.mul n (Nat.pow 2 38)))
  let a := Int.sub (e V3.x V3.x) b; let c := e V3.x V3.y; let d := e V3.x V3.z
  let p := Int.sub (Int.mul a (Int.sub (e V3.y V3.y) b)) (Int.mul c c)
  let s := Int.sub (Int.mul a (e V3.y V3.z)) (Int.mul c d)
  let r := Int.sub (Int.mul a (Int.sub (e V3.z V3.z) b)) (Int.mul d d)
  and (Int.ble' 1 a) (and (Int.ble' 1 p) (Int.ble' (Int.mul s s) (Int.mul p r)))

theorem minors {a A c d f B q x y z : ℝ} (ha : 0 < a) (hp : 0 < a * A - c * c) (h : (a * f - c * d) * (a * f - c * d) ≤ (a * A - c * c) * (a * B - d * d))
    (e : q = a * x ^ 2 + A * y ^ 2 + B * z ^ 2 + 2 * (c * (x * y)) + 2 * (d * (x * z)) + 2 * (f * (y * z))) : 0 ≤ q := by
  have k : (a * (a * A - c * c)) * q = (a * A - c * c) * (a * x + c * y + d * z) ^ 2 + ((a * A - c * c) * y + (a * f - c * d) * z) ^ 2 +
      ((a * A - c * c) * (a * B - d * d) - (a * f - c * d) * (a * f - c * d)) * z ^ 2 := by rw [e]; ring
  have : 0 ≤ (a * (a * A - c * c)) * q := by
    rw [k]
    have := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg z)
    have := mul_nonneg hp.le (sq_nonneg (a * x + c * y + d * z))
    positivity
  exact nonneg_of_mul_nonneg_right this (mul_pos ha hp)

theorem frameDet_sound {xs al : ℕ} {C : Config n} (h : frameDet xs n al = true) (hc : ∀ i : Fin n, Close (xPt xs i) (C i))
    (hC : ∀ i, ‖C i‖ = 1) : FrameLower C (al / 2 ^ 20) := by
  intro v
  let e := fun f g : V3 ℤ → ℤ => ∑ i ∈ range n, f (xPt xs i) * g (xPt xs i)
  have ee : ∀ f g : V3 ℤ → ℤ, sumN intAr (fun i => Int.mul (f (xPt xs i)) (g (xPt xs i))) n = e f g := fun f g => by
    rw [intAr_eq, sumN_eq]; rfl
  have ofn : ∀ m : ℕ, Int.ofNat m = (m : ℤ) := fun _ => rfl
  have na : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have nm : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  have np : ∀ a b : ℕ, Nat.pow a b = a ^ b := fun _ _ => rfl
  have p : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have q : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  simp only [frameDet, ee, Bool.and_eq_true, Int.ble'_eq_true] at h
  simp only [ofn, na, nm, np, p, q, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  obtain ⟨h1, h2, h3⟩ := h
  set b : ℝ := al * 2 ^ 48 + n * 2 ^ 38 with hb
  have h1 : (1 : ℝ) ≤ e V3.x V3.x - b := by rw [hb]; exact_mod_cast h1
  have h2 : (1 : ℝ) ≤ (e V3.x V3.x - b) * (e V3.y V3.y - b) - e V3.x V3.y * e V3.x V3.y := by rw [hb]; exact_mod_cast h2
  have h3 : (((e V3.x V3.x : ℝ) - b) * e V3.y V3.z - e V3.x V3.y * e V3.x V3.z) * ((e V3.x V3.x - b) * e V3.y V3.z - e V3.x V3.y * e V3.x V3.z) ≤
      ((e V3.x V3.x - b) * (e V3.y V3.y - b) - e V3.x V3.y * e V3.x V3.y) * ((e V3.x V3.x - b) * (e V3.z V3.z - b) - e V3.x V3.z * e V3.x V3.z) := by
    rw [hb]; exact_mod_cast h3
  have ex : ∑ i : Fin n, ⟪vec (xPt xs i), v⟫ ^ 2 = e V3.x V3.x * v 0 ^ 2 + e V3.y V3.y * v 1 ^ 2 + e V3.z V3.z * v 2 ^ 2 +
      2 * (e V3.x V3.y * (v 0 * v 1)) + 2 * (e V3.x V3.z * (v 0 * v 2)) + 2 * (e V3.y V3.z * (v 1 * v 2)) := by
    have c : ∀ f g : V3 ℤ → ℤ, (e f g : ℝ) = ∑ i : Fin n, (f (xPt xs i) : ℝ) * g (xPt xs i) := fun f g => by
      simp only [e]; push_cast; rw [sum_range]
    simp only [c, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_xyz, vec0, vec1, vec2]
    ring
  have low : b * ‖v‖ ^ 2 ≤ ∑ i : Fin n, ⟪vec (xPt xs i), v⟫ ^ 2 := by
    refine sub_nonneg.mp (minors (x := v 0) (y := v 1) (z := v 2) (lt_of_lt_of_le one_pos h1) (lt_of_lt_of_le one_pos h2) h3 ?_)
    rw [ex, norm_xyz]
    ring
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

/-- The net from its cleared intervals, with the sharper bound of the frames. -/
theorem tube_det {sep T R2 : ℝ} {al' : ℕ} (r : Ref (xc 0) eU X) (f : Frames n m xc al') (g : ∀ b < m + 1, frameDet (xc b) n al = true)
    (hc : ∀ a : Fin (m + 1), Clear X (centres X xc) sep a 0 R2)
    (radius : 0 ≤ R2 ∧ R2 < al / 2 ^ 20) (small : 12 * T < (al / 2 ^ 20) ^ 2) (limit : T ≤ al / 2 ^ 20 * R2 - 5 * R2 ^ 2 / 12) :
    Tube X (centres X xc : Fin (m + 1) → Config n) sep T R2 (al / 2 ^ 20) where
  unit a i := (centres_close r f a i).1
  frame a := frameDet_sound (g a a.isLt) (fun i => (centres_close r f a i).2) fun i => (centres_close r f a i).1
  radius := radius
  small := small
  limit := limit
  chain a _ h0 h1 := ⟨0, R2, h0, h1, hc a⟩

end Net
