module
public import T30.Net.Pos
public import T30.Net.Force

@[expose] public section

/-! The positivity on a piece from the kernel checks. -/

namespace Net
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option Elab.async false
open Finset T30.Ball T30.Ball.Cert CAP CAP.BallPSD
open scoped RealInnerProductSpace
variable {n : ℕ} {K : Piece} {P : Params}

/-- The kernel checks of a piece. -/
structure Piece.Checks (K : Piece) (P : Params) (cols : ℕ) : Prop where
  ok : K.Ok
  ord : P.n = K.ord
  wd : K.D.W = ⟨P.w, P.a⟩
  mix : ∀ i < K.n, K.rowOk i = true
  one : ∀ i < K.n, K.oneOk i = true
  lin : K.linOk = true
  fin : K.endOk = true
  mul : ∀ a < K.nl, K.gOk a = true
  psd : check P K.D.rows cols = true

theorem Piece.Checks.pair {cols : ℕ} (h : K.Checks P cols) {i j : ℕ} (hij : i < j) (hj : j < K.n) : K.mixOk i j = true := by
  have e : cond (Nat.blt i j) (K.mixOk i j) true = true := allB_iff (h.mix i (hij.trans hj)) j hj
  rw [show Nat.blt i j = true from Nat.blt_eq.mpr hij, cond_true] at e
  exact e

theorem mul_entry {a r : ℕ} (h : K.gOk a = true) (hr : r < 3 * K.n + 1) :
    (dec 96 90 K.g ((3 * K.n + 1) * a + r) : ℝ) = ∑ b ∈ range K.nl, (CAP.slot 48 K.h (K.nl * a + b) : ℝ) * dec 40 40 K.l ((3 * K.n + 1) * b + r) := by
  have := allB_iff h r hr
  rw [Int.beq'_eq, intAr_eq, sumN_eq] at this
  have e : dec 96 90 K.g ((3 * K.n + 1) * a + r) = ∑ b ∈ range K.nl, (CAP.slot 48 K.h (K.nl * a + b) : ℤ) * dec 40 40 K.l ((3 * K.n + 1) * b + r) := this
  rw [e]
  push_cast
  rfl

theorem gin_eq {a : ℕ} (hn : K.n = n) (h : K.gOk a = true) (u : Fin n → V3 ℝ) :
    K.gin a u = ∑ b ∈ range K.nl, (CAP.slot 48 K.h (K.nl * a + b) : ℝ) * K.lin b u := by
  have c : (K.gc a : ℝ) = ∑ b ∈ range K.nl, (CAP.slot 48 K.h (K.nl * a + b) : ℝ) * K.lc b := mul_entry h (r := 3 * K.n) (by omega)
  have p : ∀ i : Fin n, gP (ringAr ℝ) K a i (u i) = ∑ b ∈ range K.nl, (CAP.slot 48 K.h (K.nl * a + b) : ℝ) * lP (ringAr ℝ) K b i (u i) := by
    intro i
    have hi := i.isLt
    have h1 := dots3 96 90 K.g ((3 * K.n + 1) * a + 3 * i) (u i)
    rw [show gP (ringAr ℝ) K a i (u i) = _ from h1]
    have e0 := mul_entry h (r := 3 * i) (by omega)
    have e1 := mul_entry h (r := 3 * i + 1) (by omega)
    have e2 := mul_entry h (r := 3 * i + 2) (by omega)
    simp only [← add_assoc] at e1 e2
    rw [e0, e1, e2, sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    have h2 := dots3 40 40 K.l ((3 * K.n + 1) * b + 3 * i) (u i)
    rw [show lP (ringAr ℝ) K b i (u i) = _ from h2]
    ring
  rw [Piece.gin, c, sum_congr rfl fun i _ => p i, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [Piece.lin, mul_add, mul_sum]

theorem products_nonneg (hn : K.n = n) (h : ∀ a < K.nl, K.gOk a = true) {u : Fin n → V3 ℝ} (hl : ∀ a < K.nl, 0 ≤ K.lin a u) :
    0 ≤ ∑ a ∈ range K.nl, K.lin a u * K.gin a u := by
  refine sum_nonneg fun a ha => mul_nonneg (hl a (mem_range.mp ha)) ?_
  rw [gin_eq hn (h a (mem_range.mp ha))]
  exact sum_nonneg fun b hb => mul_nonneg (Nat.cast_nonneg _) (hl b (mem_range.mp hb))

theorem amgm {A B X s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : X ^ 2 ≤ 4 * A * B) : X * s ≤ A + B * s ^ 2 := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have := mul_le_mul_of_nonneg_right h (sq_nonneg s)
  nlinarith [sq_nonneg (A - B * s ^ 2)]

theorem end_sound (h : K.endOk = true) :
    0 ≤ (K.kap : ℝ) ∧ (401 : ℝ) ≤ K.D.la ∧ (10 * (K.lam : ℝ) + K.nu) ^ 2 ≤ 4 * K.kap * ((K.D.la - 401) * 2 ^ 151) := by
  unfold Piece.endOk at h
  rw [Bool.and_eq_true, Int.ble'_eq_true] at h
  obtain ⟨h, hl⟩ := h
  have hl' : (401 : ℝ) ≤ K.D.la := by exact_mod_cast hl
  generalize K.kap = z at h ⊢
  rcases z with k | k
  · have h : (10 * K.lam + K.nu) ^ 2 ≤ 4 * k * ((K.D.la - 401).toNat * 2 ^ 151) := Nat.le_of_ble_eq_true h
    have t : (((K.D.la - 401).toNat : ℕ) : ℝ) = K.D.la - 401 := by
      have : (((K.D.la - 401).toNat : ℕ) : ℤ) = K.D.la - 401 := Int.toNat_of_nonneg (by omega)
      have : ((((K.D.la - 401).toNat : ℕ) : ℤ) : ℝ) = ((K.D.la - 401 : ℤ) : ℝ) := by rw [this]
      push_cast at this
      exact this
    have h : (((10 * K.lam + K.nu) ^ 2 : ℕ) : ℝ) ≤ ((4 * k * ((K.D.la - 401).toNat * 2 ^ 151) : ℕ) : ℝ) := Nat.cast_le.mpr h
    refine ⟨by simp, hl', ?_⟩
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, t] at h
    simpa using h
  · exact absurd h Bool.false_ne_true

theorem linear_small (h : K.linOk = true) (hn : K.n = n) (n32 : n ≤ 32) (d : Config n) :
    |∑ i : Fin n, (K.linI i 0 * (v3 (d i)).x + K.linI i 1 * (v3 (d i)).y + K.linI i 2 * (v3 (d i)).z)| ≤ 10 * K.lam * √(mass d) := by
  have c : ∀ i : Fin n, ∀ m < 3, |(K.linI i m : ℝ)| ≤ K.lam := fun i m hm => by
    have := Nat.le_of_ble_eq_true (allB_iff (allB_iff h i (by rw [hn]; exact i.isLt)) m hm)
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast this
  have L0 : (0 : ℝ) ≤ K.lam := Nat.cast_nonneg _
  have B0 : 0 ≤ mass d := sum_nonneg fun _ _ => sq_nonneg _
  have a : |∑ i : Fin n, (K.linI i 0 * (v3 (d i)).x + K.linI i 1 * (v3 (d i)).y + K.linI i 2 * (v3 (d i)).z)| ≤ K.lam * ∑ i, l1 (v3 (d i)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, l1, mul_add, mul_add]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (c i 0 (by norm_num)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (c i 1 (by norm_num)) (abs_nonneg _))) (mul_le_mul_of_nonneg_right (c i 2 (by norm_num)) (abs_nonneg _))
  have b : ∑ i, l1 (v3 (d i)) ≤ 10 * √(mass d) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, Real.sq_sqrt B0]
    have q := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => l1 (v3 (d i)))
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at q
    have r : ∑ i, l1 (v3 (d i)) ^ 2 ≤ 3 * mass d := by
      rw [mass, mul_sum]
      exact sum_le_sum fun i _ => by rw [← nn_v3]; exact l1_sq _
    have n32 : (n : ℝ) ≤ 32 := by exact_mod_cast n32
    have := mul_le_mul n32 r (sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
    linarith
  refine a.trans ((mul_le_mul_of_nonneg_left b L0).trans (le_of_eq (by ring)))

/-- The sum of the gauge terms is small. -/
theorem gauge_small {x : Fin n → V3 ℤ} {X d : Config n} (c : ∀ i, Close (x i) (X i)) (g : Gauge X d) :
    let C := fun i : Fin n => cross3 (ringAr ℝ) (cst3 (ringAr ℝ) (x i)) (v3 (d i))
    (∑ i, (C i).x) ^ 2 + (∑ i, (C i).y) ^ 2 + (∑ i, (C i).z) ^ 2 ≤ 9 * n * mass d := by
  intro C
  have sq : (∑ i, l1 (v3 (d i))) ^ 2 ≤ 3 * n * mass d := by
    have a := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => l1 (v3 (d i)))
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at a
    have b : ∑ i, l1 (v3 (d i)) ^ 2 ≤ 3 * mass d := by
      rw [mass, mul_sum]
      exact sum_le_sum fun i _ => by rw [← nn_v3]; exact l1_sq _
    have := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have s0 : 0 ≤ ∑ i, l1 (v3 (d i)) := sum_nonneg fun i _ => l1_nonneg _
  have key : ∀ f : Fin n → ℝ, (∀ i, |f i| ≤ l1 (v3 (d i))) → (∑ i, f i) ^ 2 ≤ 3 * n * mass d := by
    intro f hf
    refine le_trans ?_ sq
    rw [← sq_abs (∑ i, f i)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hf i)) 2
  have two : ∀ {a b p q : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * p - b * q| ≤ |p| + |q| := by
    intro a b p q ha hb
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_right ha (abs_nonneg p)
    have := mul_le_mul_of_nonneg_right hb (abs_nonneg q)
    linarith
  have ex : ∑ i, (C i).x = -∑ i, ((2 ^ 34 * X i 1 - (x i).y) * d i 2 - (2 ^ 34 * X i 2 - (x i).z) * d i 1) := by
    have := g 2 1
    rw [← sub_eq_zero, ← sum_sub_distrib] at this
    rw [← sum_neg_distrib, ← sub_eq_zero, ← sum_sub_distrib]
    rw [show (0 : ℝ) = 2 ^ 34 * 0 by ring, ← this, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [C, cross3, cst3, v3, ar_sub, ar_mul, ar_int]
    ring
  have ey : ∑ i, (C i).y = -∑ i, ((2 ^ 34 * X i 2 - (x i).z) * d i 0 - (2 ^ 34 * X i 0 - (x i).x) * d i 2) := by
    have := g 0 2
    rw [← sub_eq_zero, ← sum_sub_distrib] at this
    rw [← sum_neg_distrib, ← sub_eq_zero, ← sum_sub_distrib]
    rw [show (0 : ℝ) = 2 ^ 34 * 0 by ring, ← this, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [C, cross3, cst3, v3, ar_sub, ar_mul, ar_int]
    ring
  have ez : ∑ i, (C i).z = -∑ i, ((2 ^ 34 * X i 0 - (x i).x) * d i 1 - (2 ^ 34 * X i 1 - (x i).y) * d i 0) := by
    have := g 1 0
    rw [← sub_eq_zero, ← sum_sub_distrib] at this
    rw [← sum_neg_distrib, ← sub_eq_zero, ← sum_sub_distrib]
    rw [show (0 : ℝ) = 2 ^ 34 * 0 by ring, ← this, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [C, cross3, cst3, v3, ar_sub, ar_mul, ar_int]
    ring
  rw [ex, ey, ez, neg_sq, neg_sq, neg_sq]
  have b1 := key _ fun i => (two (p := d i 2) (q := d i 1) (c i).2.1 (c i).2.2).trans (by
    change _ ≤ |d i 0| + |d i 1| + |d i 2|; have := abs_nonneg (d i 0); linarith)
  have b2 := key _ fun i => (two (p := d i 0) (q := d i 2) (c i).2.2 (c i).1).trans (by
    change _ ≤ |d i 0| + |d i 1| + |d i 2|; have := abs_nonneg (d i 1); linarith)
  have b3 := key _ fun i => (two (p := d i 1) (q := d i 0) (c i).1 (c i).2.1).trans (by
    change _ ≤ |d i 0| + |d i 1| + |d i 2|; have := abs_nonneg (d i 2); linarith)
  linarith

/-- **Positivity on a piece** from the kernel checks. -/
theorem Piece.Checks.pos {cols : ℕ} (h : K.Checks P cols) (hn : K.n = n) {ι : Type} {C : ι → Config n} {a : ι}
    (hC : ∀ i, ‖C a i‖ = 1) (hc : ∀ i : Fin n, Close (K.xP i) (C a i)) {lo R2 c0 μ : ℝ} (h2 : R2 ≤ 1 / 3)
    (hR : R2 * 2 ^ 16 ≤ K.D.R2) (h0 : (K.c0 : ℝ) ≤ 2 ^ 171 * c0) (hμ : 2 ^ 171 * μ ≤ K.nu)
    (hl : ∀ d : Config n, (∀ i, ‖C a i + d i‖ = 1) → 0 < mass d → lo ≤ mass d → mass d ≤ R2 → Cell C a d →
      ∀ b < K.nl, 0 ≤ K.lin b fun i => v3 (d i)) :
    PosOn C a K.wf lo R2 c0 μ := by
  intro d hd hg m0 ml mR cell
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
  have pn := products_nonneg hn h.mul (hl d hd m0 ml mR cell)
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
  have fin : 2 ^ 171 * (μ * √(mass d)) < 2 ^ 171 * (polSum X K.wf d + c0) := by
    linarith
  exact lt_of_mul_lt_mul_left fin (by positivity)

end Net
