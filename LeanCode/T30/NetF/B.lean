module
public import T30.NetF.A

@[expose] public section

/-! Soundness of the form pieces, second part: the planes, the shells, and the cleared interval. -/
noncomputable section
namespace Net
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option Elab.async false
open Finset T30.Ball T30.Ball.Cert CAP CAP.BallPSD
open scoped RealInnerProductSpace
variable {n : ℕ} {Z : Cert} {W : Cells} {ι : Type} {C : ι → Config n} {a : ι} {X : Config n}

/-! ### The planes -/

/-- `cut_sound` with a free right side: `⟨D, d⟩ ≤ |D|² / 2 + s`. -/
theorem cut_gen (hn : Z.K.n = n) (n32 : n ≤ 32) (hC : ∀ i, ‖C a i‖ = 1) (hc : ∀ i : Fin n, Close (Z.K.xP i) (C a i)) {b : ι} {xb : ℕ}
    (hb : ∀ i, ‖C b i‖ = 1) (cb : ∀ i : Fin n, Close (xPt xb i) (C b i)) {k tau q : ℕ} {neg : Bool} (ht : permOk Z.K.n tau = true)
    (hq : 1 ≤ quatN q) (h : allB (fun i => nearOk (quatN q) (Z.K.lV k i) (xPt Z.K.xs i) (quat q neg (xPt xb (slot 6 tau i)))) Z.K.n = true)
    {c s : ℝ} (hk : (Z.K.sqL k : ℝ) + 819 * 2 ^ 35 ≤ c * 2 ^ 69) {d : Config n} (h1 : √(mass d) ≤ 1)
    (cell : ∀ (τ : Equiv.Perm (Fin n)) (Q : V ≃ₗᵢ[ℝ] V), dotC (Q ∘ C b ∘ τ - C a) d ≤ mass (Q ∘ C b ∘ τ - C a) / 2 + s) :
    0 ≤ c + s + dotC (Z.K.grad k) d := by
  rw [hn] at ht
  obtain ⟨τ, hτ⟩ := perm_sound ht
  obtain ⟨Q, hQ⟩ := quat_sound neg hq
  have N0 : (0 : ℝ) < quatN q := by exact_mod_cast (show 0 < quatN q by omega)
  set D : Config n := Q ∘ C b ∘ τ - C a with hD
  have dl := cell τ Q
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
  refine fun_nonneg (A := D) (k := -1) (m := -(mass D / 2 + s)) (δ := 63 / 2 ^ 34) (by linarith) (by positivity) near h1 ?_
  have e := sqL_eq (Z := Z) hn k
  rw [e] at hk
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

/-- **The planes are nonnegative**; those with the mark `ball` with the help of `|d|²`. -/
theorem plane_row (hn : Z.K.n = n) (n32 : n ≤ 32) {xc : ℕ → ℕ} {m : ℕ} {num : ℕ → ι} (hC : ∀ b i, ‖C b i‖ = 1)
    (hc : ∀ i : Fin n, Close (Z.K.xP i) (C a i)) (hb : ∀ b < m, ∀ i : Fin n, Close (xPt (xc b) i) (C (num b) i))
    {j : ℕ} (h : W.planeOk Z xc m j = true) {d : Config n} (h1 : √(mass d) ≤ 1) (cell : Cell C a d)
    (out : ∀ (τ : Equiv.Perm (Fin n)) (Q : V ≃ₗᵢ[ℝ] V), (W.ball : ℝ) / 2 ^ 34 ≤ mass (d - (Q ∘ C (num 0) ∘ τ - C a))) :
    0 ≤ ((dec 40 40 W.l ((3 * Z.K.n + 1) * j + 3 * Z.K.n) : ℤ) : ℝ) + (cond (W.P j).ball 1 0 : ℝ) * (2 ^ 33 * mass d) +
      rowDot (fun r => dec 40 40 W.l ((3 * Z.K.n + 1) * j + r)) d := by
  have p : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have ad : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have ofn : ∀ m : ℕ, Int.ofNat m = (m : ℤ) := fun _ => rfl
  have hn' : (Z.rows W).K.n = n := hn
  rw [show rowDot (fun r => dec 40 40 W.l ((3 * Z.K.n + 1) * j + r)) d = 2 ^ 34 * dotC ((Z.rows W).K.grad j) d from rowDot_grad (K := (Z.rows W).K) hn' j d]
  change 0 ≤ (((Z.rows W).K.lc j : ℤ) : ℝ) + _ + _
  unfold Cells.planeOk at h
  rcases hP : W.P j with ⟨b, tau, q, neg, ball⟩
  rw [hP] at h
  simp only [Bool.and_eq_true, Int.ble'_eq_true] at h
  obtain ⟨c0, c1, c2, c3, c4⟩ := h
  have c0 := Nat.blt_eq.mp c0
  cases ball with
  | false =>
    have c4 : (Z.rows W).K.sqL j + 819 * 2 ^ 35 ≤ (Z.rows W).K.lc j * 2 ^ 35 := by
      simpa only [cond_false, Int.ble'_eq_true, p, ad, pw_cast] using c4
    have c4 : ((Z.rows W).K.sqL j : ℝ) + 819 * 2 ^ 35 ≤ (Z.rows W).K.lc j * 2 ^ 35 := by exact_mod_cast c4
    have := cut_gen (Z := Z.rows W) (c := ((Z.rows W).K.lc j : ℝ) / 2 ^ 34) (s := 0) hn' n32 (hC a) hc (hC (num b)) (hb b c0) c1 c2 c3
      (by linarith) h1 fun τ Q => by rw [add_zero]; exact cell.dot_le (num b) τ Q
    simp only [cond_false, zero_mul, add_zero]
    have := mul_nonneg (by positivity : (0:ℝ) ≤ 2 ^ 34) this
    refine this.trans (le_of_eq ?_)
    ring
  | true =>
    simp only [cond_true, Bool.and_eq_true, Int.ble'_eq_true, p, ad, ofn, pw_cast] at c4
    obtain ⟨b0, c4⟩ := c4
    have b0 : b = 0 := Nat.eq_of_beq_eq_true b0
    subst b0
    have c4 : ((Z.rows W).K.sqL j : ℝ) + 819 * 2 ^ 35 ≤ (Z.rows W).K.lc j * 2 ^ 35 + W.ball * 2 ^ 34 := by exact_mod_cast c4
    have := cut_gen (Z := Z.rows W) (c := ((Z.rows W).K.lc j : ℝ) / 2 ^ 34 + W.ball / 2 ^ 35) (s := (mass d - W.ball / 2 ^ 34) / 2)
      hn' n32 (hC a) hc (hC (num 0)) (hb 0 c0) c1 c2 c3 (by linarith) h1 fun τ Q => by
        have := out τ Q
        rw [mass_sub] at this
        linarith
    simp only [cond_true, one_mul]
    have := mul_nonneg (by positivity : (0:ℝ) ≤ 2 ^ 34) this
    refine this.trans (le_of_eq ?_)
    ring

/-! ### The shells -/

theorem chain_sound (h : W.chainOk Z = true) {t : ℝ} (hl : (W.lo : ℝ) ≤ t) (hh : t ≤ Z.hi) :
    ∃ k < W.ns, ((W.S k).lo : ℝ) ≤ t ∧ t ≤ (W.S k).hi := by
  unfold Cells.chainOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1 := Nat.blt_eq.mp h1
  have h2 : ((W.S 0).lo : ℝ) ≤ W.lo := by exact_mod_cast Nat.le_of_ble_eq_true h2
  have h3 : (Z.hi : ℝ) ≤ (W.S (W.ns - 1)).hi := by exact_mod_cast Nat.le_of_ble_eq_true h3
  have key : ∀ m < W.ns, t ≤ (W.S m).hi → ∃ k < W.ns, ((W.S k).lo : ℝ) ≤ t ∧ t ≤ (W.S k).hi := by
    intro m
    induction m with
    | zero => intro hm ht; exact ⟨0, hm, h2.trans hl, ht⟩
    | succ m ih =>
      intro hm ht
      rcases le_total t (W.S m).hi with c | c
      · exact ih (by omega) c
      · have e : ((W.S (m + 1)).lo : ℝ) ≤ (W.S m).hi := by
          exact_mod_cast Nat.le_of_ble_eq_true (allB_iff h4 m (show m < W.ns - 1 by omega))
        exact ⟨m + 1, hm, e.trans c, ht⟩
  exact key (W.ns - 1) (by omega) (hh.trans h3)

theorem between {A B lo hi t : ℝ} (h1 : 0 ≤ A + B * lo) (h2 : 0 ≤ A + B * hi) (l : lo ≤ t) (u : t ≤ hi) : 0 ≤ A + B * t := by
  rcases le_total 0 B with c | c
  · linarith [mul_le_mul_of_nonneg_left l c]
  · linarith [mul_le_mul_of_nonpos_left u c]

/-- **The inequality of the form on a shell.** `Φ` is the energy gap with the work of the force. -/
theorem shell_sound (hn : Z.K.n = n) (hsz : W.sizeOk = true) (hdir : ∀ k < W.nd, W.dirOk k = true) (hcomb : ∀ k < W.ne, W.combOk Z k = true)
    {d : Config n} (hp : ∀ j < W.m, 0 ≤ ((dec 40 40 W.l ((3 * Z.K.n + 1) * j + 3 * Z.K.n) : ℤ) : ℝ) + (cond (W.P j).ball 1 0 : ℝ) * (2 ^ 33 * mass d) +
      rowDot (fun r => dec 40 40 W.l ((3 * Z.K.n + 1) * j + r)) d) {k : ℕ} (hs : W.shellOk Z k = true)
    (hl : ((W.S k).lo : ℝ) / 2 ^ 34 ≤ mass d) (hh : mass d ≤ (W.S k).hi / 2 ^ 34) {Φ : ℝ}
    (hΦ : Z.still = true ∧ 0 ≤ Φ ∨ Z.still = false ∧ (W.gap : ℝ) / 2 ^ 68 - dotC ((Z.rows W).K.grad W.m) d - 27 / 2 ^ 20 * √(mass d) ≤ Φ) :
    (Z.K.h : ℝ) / 2 ^ 40 * (dotC (Z.K.grad 0) d ^ 2 + dotC (Z.K.grad 1) d ^ 2) < Φ + ((Z.K.D.la : ℝ) - 401) / 2 ^ 20 * mass d := by
  have p : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have q : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  have ad : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have ofn : ∀ m : ℕ, Int.ofNat m = (m : ℤ) := fun _ => rfl
  have z0 : ∀ m : ℕ, Nat.add m 0 = m := fun _ => rfl
  have nm : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  have np : ∀ a b : ℕ, Nat.pow a b = a ^ b := fun _ _ => rfl
  simp only [Cells.sizeOk, Bool.and_eq_true] at hsz
  have nd0 := Nat.blt_eq.mp hsz.1
  have ka0 : (0:ℝ) < W.ka := by exact_mod_cast Nat.blt_eq.mp hsz.2.1
  have comb := fun k hk => comb_sound (Z := Z) (W := W) hn (hcomb k hk) hp
  have t0 : 0 ≤ mass d := sum_nonneg fun _ _ => sq_nonneg _
  unfold Cells.shellOk at hs
  generalize W.S k = T at hs hl hh
  generalize dotC (Z.K.grad 0) d = x at comb ⊢
  generalize dotC (Z.K.grad 1) d = y at comb ⊢
  generalize dotC ((Z.rows W).K.grad W.m) d = z at comb hΦ
  generalize mass d = t at comb hl hh t0 hΦ ⊢
  simp only [Bool.and_eq_true] at hs
  obtain ⟨r1, hs⟩ := hs
  have r1 : T.hi * 2 ^ 34 ≤ T.r * T.r := Nat.le_of_ble_eq_true r1
  have r1 : (T.hi : ℝ) * 2 ^ 34 ≤ T.r * T.r := by exact_mod_cast r1
  have rt : 2 ^ 34 * √t ≤ T.r := by
    have : √t ≤ T.r / 2 ^ 34 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, hh.trans ?_⟩
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right r1 (by positivity : (0:ℝ) ≤ 2 ^ 34)]
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have th : 2 ^ 34 * t ≤ T.hi := by rw [le_div_iff₀ (by positivity)] at hh; linarith
  have tl : (T.lo : ℝ) ≤ 2 ^ 34 * t := by rw [div_le_iff₀ (by positivity)] at hl; linarith
  have top : ∀ C : Comb, 2 ^ 34 * ((C.c0 : ℝ) + C.s * √t) + 2 ^ 67 * (C.c1 * t) ≤ C.top T := by
    intro C
    have e : ((C.top T : ℤ) : ℝ) = C.c0 * 2 ^ 34 + C.s * T.r + C.c1 * T.hi * 2 ^ 33 := by
      simp only [Comb.top, p, ad, ofn, pw_cast, nm]; push_cast; ring
    rw [e]
    have a1 := mul_le_mul_of_nonneg_left rt (Nat.cast_nonneg (α := ℝ) C.s)
    have a2 := mul_le_mul_of_nonneg_left th (Nat.cast_nonneg (α := ℝ) C.c1)
    linarith
  cases hE : T.empty with
  | true =>
    rw [hE] at hs
    simp only [cond_true, Bool.and_eq_true, Int.beq'_eq, Int.ble'_eq_true] at hs
    obtain ⟨e1, e2, e3, e4, e5⟩ := hs
    have c := comb T.e (Nat.blt_eq.mp e1)
    rw [e2, e3, e4] at c
    have b := top (W.E T.e)
    have e5 : 1 + (W.E T.e).top T ≤ 0 := e5
    have e5 : (1:ℝ) + ((W.E T.e).top T : ℤ) ≤ 0 := by exact_mod_cast e5
    exfalso
    push_cast at c
    have c := mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ 2 ^ 68)
    have i : (2:ℝ) ^ 68 * (((W.E T.e).c0 + (W.E T.e).s * √t) / 2 ^ 34 + (W.E T.e).c1 * t / 2) =
      2 ^ 34 * ((W.E T.e).c0 + (W.E T.e).s * √t) + 2 ^ 67 * ((W.E T.e).c1 * t) := by ring
    rw [i] at c
    linarith
  | false =>
    rw [hE] at hs
    simp only [cond_false, Bool.and_eq_true] at hs
    obtain ⟨d1, d2, d3, d4, d5⟩ := hs
    have dirs := W.dirs_sound nd0 hdir (x := x) (y := y) (H := T.h / 2 ^ 34) fun i hi => by
      have g := allB_iff d1 i hi
      simp only [Bool.and_eq_true, Int.beq'_eq, Int.ble'_eq_true, p, ofn, pw_cast] at g
      obtain ⟨g1, g2, g3, g4, g5⟩ := g
      have c := comb _ (Nat.blt_eq.mp g1)
      rw [g2, g3, g4] at c
      have b := top (W.E (slot 12 T.e i))
      have g5 : (((W.E (slot 12 T.e i)).top T : ℤ) : ℝ) ≤ T.h * 2 ^ 34 := by exact_mod_cast g5
      have c := mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ 2 ^ 68)
      have i : (2:ℝ) ^ 68 * (((W.E (slot 12 T.e i)).c0 + (W.E (slot 12 T.e i)).s * √t) / 2 ^ 34 + (W.E (slot 12 T.e i)).c1 * t / 2) =
        2 ^ 34 * ((W.E (slot 12 T.e i)).c0 + (W.E (slot 12 T.e i)).s * √t) + 2 ^ 67 * ((W.E (slot 12 T.e i)).c1 * t) := by ring
      rw [i] at c
      push_cast at c
      refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < 2 ^ 68)
      rw [show (2:ℝ) ^ 68 * (T.h / 2 ^ 34) = T.h * 2 ^ 34 by ring]
      linarith
    have d2 : Z.K.h * (T.h * T.h) ≤ T.q * W.ka * 2 ^ 20 := Nat.le_of_ble_eq_true d2
    have d2 : (Z.K.h : ℝ) * (T.h * T.h) ≤ T.q * W.ka * 2 ^ 20 := by exact_mod_cast d2
    have price : (Z.K.h : ℝ) / 2 ^ 40 * (x ^ 2 + y ^ 2) ≤ T.q / 2 ^ 88 := by
      have m := mul_le_mul_of_nonneg_left dirs (Nat.cast_nonneg (α := ℝ) Z.K.h)
      have m' : (W.ka : ℝ) * (2 ^ 68 * ((Z.K.h : ℝ) * (x ^ 2 + y ^ 2))) ≤ W.ka * (2 ^ 20 * T.q) := by
        have e : (W.ka : ℝ) * (2 ^ 68 * ((Z.K.h : ℝ) * (x ^ 2 + y ^ 2))) = 2 ^ 68 * (Z.K.h * (W.ka * (x ^ 2 + y ^ 2))) := by ring
        have e' : (2:ℝ) ^ 68 * (Z.K.h * ((T.h : ℝ) / 2 ^ 34) ^ 2) = Z.K.h * (T.h * T.h) := by ring
        have := mul_le_mul_of_nonneg_left m (by positivity : (0:ℝ) ≤ 2 ^ 68)
        rw [e'] at this
        rw [e]
        refine this.trans (d2.trans (le_of_eq (by ring)))
      have m'' := le_of_mul_le_mul_left m' ka0
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    refine lt_of_le_of_lt price ?_
    unfold Cells.endOk at d4 d5
    rcases hΦ with ⟨st, f0⟩ | ⟨st, f0⟩
    · rw [st] at d4 d5
      simp only [cond_true, Int.ble'_eq_true, p, q, ad, ofn, pw_cast] at d4 d5
      have d4 : (1:ℝ) + T.q ≤ (Z.K.D.la - 401) * (T.lo * 2 ^ 34) := by exact_mod_cast d4
      have d5 : (1:ℝ) + T.q ≤ (Z.K.D.la - 401) * (T.hi * 2 ^ 34) := by exact_mod_cast d5
      have b := between (A := -(1 + T.q : ℝ)) (B := ((Z.K.D.la : ℝ) - 401) * 2 ^ 34) (by linarith) (by linarith) tl th
      rw [div_lt_iff₀ (by positivity)]
      have e : (Φ + ((Z.K.D.la : ℝ) - 401) / 2 ^ 20 * t) * 2 ^ 88 = Φ * 2 ^ 88 + ((Z.K.D.la : ℝ) - 401) * 2 ^ 34 * (2 ^ 34 * t) := by ring
      rw [e]
      have := mul_nonneg f0 (by positivity : (0:ℝ) ≤ 2 ^ 88)
      linarith
    · rw [st] at d3 d4 d5
      simp only [cond_false, Bool.and_eq_true, Int.beq'_eq, Int.ble'_eq_true, p, q, ad, ofn, pw_cast, nm] at d3 d4 d5
      obtain ⟨g1, g2, g3, g4⟩ := d3
      have c := comb _ (Nat.blt_eq.mp g1)
      rw [g2, g3, g4] at c
      generalize W.E T.f = F at c d4 d5
      push_cast at d4 d5 c
      have d4 : (1:ℝ) + T.q + (F.c0 + 27 * T.r) * 2 ^ 34 + F.s * T.r + F.c1 * T.lo * 2 ^ 33 ≤ W.gap * 2 ^ 20 + (Z.K.D.la - 401) * (T.lo * 2 ^ 34) := by exact_mod_cast d4
      have d5 : (1:ℝ) + T.q + (F.c0 + 27 * T.r) * 2 ^ 34 + F.s * T.r + F.c1 * T.hi * 2 ^ 33 ≤ W.gap * 2 ^ 20 + (Z.K.D.la - 401) * (T.hi * 2 ^ 34) := by exact_mod_cast d5
      have b := between (A := (W.gap : ℝ) * 2 ^ 20 - (1 + T.q + (F.c0 + 27 * T.r) * 2 ^ 34 + F.s * T.r)) (B := ((Z.K.D.la : ℝ) - 401) * 2 ^ 34 - F.c1 * 2 ^ 33)
        (by linarith) (by linarith) tl th
      rw [div_lt_iff₀ (by positivity)]
      have a1 := mul_le_mul_of_nonneg_left rt (Nat.cast_nonneg (α := ℝ) F.s)
      have f1 := mul_le_mul_of_nonneg_right f0 (by positivity : (0:ℝ) ≤ 2 ^ 88)
      have c1 := mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ 2 ^ 68)
      have e1 : ((W.gap : ℝ) / 2 ^ 68 - z - 27 / 2 ^ 20 * √t) * 2 ^ 88 = W.gap * 2 ^ 20 - 2 ^ 88 * z - 27 * 2 ^ 34 * (2 ^ 34 * √t) := by ring
      have e2 : (2:ℝ) ^ 68 * ((F.c0 + F.s * √t) / 2 ^ 34 + F.c1 * t / 2) = 2 ^ 34 * F.c0 + F.s * (2 ^ 34 * √t) + F.c1 * 2 ^ 33 * (2 ^ 34 * t) := by ring
      have e3 : (Φ + ((Z.K.D.la : ℝ) - 401) / 2 ^ 20 * t) * 2 ^ 88 = Φ * 2 ^ 88 + ((Z.K.D.la : ℝ) - 401) * 2 ^ 34 * (2 ^ 34 * t) := by ring
      rw [e1] at f1
      rw [e2] at c1
      rw [e3]
      linarith

end Net
