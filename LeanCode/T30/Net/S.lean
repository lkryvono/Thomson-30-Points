module
public import T30.Net.K
public import T30.R5.P2

@[expose] public section

/-! The polynomials of a piece in commutative rings, their degrees and sizes, and the estimates from the kernel checks. -/

namespace Net
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000
set_option Elab.async false
open MvPolynomial Finset T30.Ball.Kro T30.Ball.Cert

section ring
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (K : Piece)

theorem map_lP (a i : ℕ) (u : V3 R) : f (lP (ringAr R) K a i u) = lP (ringAr S) K a i (u.map f) := by
  rw [lP, map_dots]; rfl
theorem map_gP (a i : ℕ) (u : V3 R) : f (gP (ringAr R) K a i u) = gP (ringAr S) K a i (u.map f) := by
  rw [gP, map_dots]; rfl
theorem qP_eq (i j : ℕ) (u v : V3 R) : qP (ringAr R) K i j u v = ∑ a ∈ range K.nl,
    (lP (ringAr R) K a i u * gP (ringAr R) K a j v + gP (ringAr R) K a i u * lP (ringAr R) K a j v) := sumN_eq _ _
theorem sP_eq (i : ℕ) (u : V3 R) : sP (ringAr R) K i u = ∑ a ∈ range K.nl, lP (ringAr R) K a i u * gP (ringAr R) K a i u :=
  sumN_eq _ _
theorem map_qP (i j : ℕ) (u v : V3 R) : f (qP (ringAr R) K i j u v) = qP (ringAr S) K i j (u.map f) (v.map f) := by
  rw [qP_eq, qP_eq, map_sum]
  exact sum_congr rfl fun a _ => by rw [map_add, map_mul, map_mul, map_lP, map_lP, map_gP, map_gP]
theorem map_sP (i : ℕ) (u : V3 R) : f (sP (ringAr R) K i u) = sP (ringAr S) K i (u.map f) := by
  rw [sP_eq, sP_eq, map_sum]
  exact sum_congr rfl fun a _ => by rw [map_mul, map_lP, map_gP]

theorem pairP_eq (i j : ℕ) (u v : V3 R) : pairP (ringAr R) K i j u v =
    hP (ringAr R) K.D.W (K.ptD i) (K.ptD j) (K.prD i j) u v - (pw 63 : R) * qP (ringAr R) K i j u v := rfl
theorem map_pairP (i j : ℕ) (u v : V3 R) : f (pairP (ringAr R) K i j u v) = pairP (ringAr S) K i j (u.map f) (v.map f) := by
  rw [pairP_eq, pairP_eq, map_sub, map_mul, map_hP, map_qP, map_intCast]

theorem lastP_eq (i : ℕ) (u : V3 R) : lastP (ringAr R) K i u =
    (K.last (9 * i + 3) : R) * (u.x * u.x) + (K.last (9 * i + 4) : R) * (u.x * u.y) + (K.last (9 * i + 5) : R) * (u.x * u.z)
      + (K.last (9 * i + 6) : R) * (u.y * u.y) + (K.last (9 * i + 7) : R) * (u.y * u.z) + (K.last (9 * i + 8) : R) * (u.z * u.z) := rfl
theorem map_lastP (i : ℕ) (u : V3 R) : f (lastP (ringAr R) K i u) = lastP (ringAr S) K i (u.map f) := by
  rw [lastP_eq, lastP_eq]; simp

/-- The terms of a point and its part of the pairs. -/
noncomputable def ownP (A : Ar R) (K : Piece) (i : ℕ) (u : V3 R) : R :=
  A.add (ptP A K.D.W K.D.R2 K.D.la (K.ptD i) (K.diD i) u)
    (sumN A (fun j => cond (Nat.blt i j) (zP A K.D.W (K.ptD i) (K.ptD j) (K.prD i j) u (zero3 A))
      (cond (Nat.blt j i) (zP A K.D.W (K.ptD j) (K.ptD i) (K.prD j i) (zero3 A) u) (A.int (Int.ofNat 0)))) K.n)

theorem ownP_eq (i : ℕ) (u : V3 R) : ownP (ringAr R) K i u =
    ptP (ringAr R) K.D.W K.D.R2 K.D.la (K.ptD i) (K.diD i) u +
      ∑ j ∈ range K.n, if i < j then zP (ringAr R) K.D.W (K.ptD i) (K.ptD j) (K.prD i j) u (zero3 (ringAr R))
        else if j < i then zP (ringAr R) K.D.W (K.ptD j) (K.ptD i) (K.prD j i) (zero3 (ringAr R)) u else 0 := by
  rw [ownP, sumN_eq]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  by_cases h : i < j
  · rw [if_pos h, show Nat.blt i j = true from Nat.blt_eq.mpr h]; rfl
  · rw [if_neg h, show Nat.blt i j = false from Bool.eq_false_iff.mpr fun c => h (Nat.blt_eq.mp c)]
    by_cases h' : j < i
    · rw [if_pos h', show Nat.blt j i = true from Nat.blt_eq.mpr h']; rfl
    · rw [if_neg h', show Nat.blt j i = false from Bool.eq_false_iff.mpr fun c => h' (Nat.blt_eq.mp c)]; exact Int.cast_zero
theorem map_ownP (i : ℕ) (u : V3 R) : f (ownP (ringAr R) K i u) = ownP (ringAr S) K i (u.map f) := by
  rw [ownP_eq, ownP_eq, map_add, map_ptP, map_sum]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  split_ifs
  · rw [map_zP, map_zero3]
  · rw [map_zP, map_zero3]
  · exact map_zero f

theorem oneP_eq (i : ℕ) (u : V3 R) : oneP (ringAr R) K i u =
    ownP (ringAr R) K i u - (pw 63 : R) * sP (ringAr R) K i u - (pw 137 : R) * lastP (ringAr R) K i u := rfl
theorem map_oneP (i : ℕ) (u : V3 R) : f (oneP (ringAr R) K i u) = oneP (ringAr S) K i (u.map f) := by
  rw [oneP_eq, oneP_eq, map_sub, map_sub, map_mul, map_mul, map_ownP, map_sP, map_lastP, map_intCast, map_intCast]
end ring

/-! ### Sizes -/
variable {n : ℕ} {K : Piece} {u v : V3 (MvPolynomial (Fin n) ℤ)}

/-- The sizes of the numbers of a piece. -/
structure Piece.Ok (K : Piece) : Prop where
  dat : K.D.Ok
  n : K.n ≤ 32
  nl : K.nl ≤ 64

theorem bc_ptD (K : Piece) (i : ℕ) : BC (K.ptD i).x (2 ^ 36) :=
  ⟨dec_le (w := 37) (a := 37) (by norm_num), dec_le (w := 37) (a := 37) (by norm_num), dec_le (w := 37) (a := 37) (by norm_num)⟩
theorem pr_c (K : Piece) (i j : ℕ) : (K.prD i j).c < 2 ^ 40 := by
  change 68719476752 < 2 ^ 40; norm_num

theorem lP_B (a i : ℕ) (hu : BV u) : B 1 1 (2 ^ 41) (lP (ringAr _) K a i u) :=
  (B.dots (w := 40) (a := 40) K.l (by norm_num) [u.x, u.y, u.z] zero_le_one (lo := 1) (hi := 1)
    (by simp only [List.forall_mem_cons]; exact ⟨hu.1, hu.2.1, hu.2.2, fun _ h => absurd h List.not_mem_nil⟩) _).mono le_rfl le_rfl (by norm_num)
theorem gP_B (a i : ℕ) (hu : BV u) : B 1 1 (2 ^ 91) (gP (ringAr _) K a i u) :=
  (B.dots (w := 96) (a := 90) K.g (by norm_num) [u.x, u.y, u.z] zero_le_one (lo := 1) (hi := 1)
    (by simp only [List.forall_mem_cons]; exact ⟨hu.1, hu.2.1, hu.2.2, fun _ h => absurd h List.not_mem_nil⟩) _).mono le_rfl le_rfl (by norm_num)

theorem nl_le (hK : K.Ok) {M N : ℤ} (hM : 0 ≤ M) (h : 64 * M ≤ N) : (K.nl : ℤ) * M ≤ N := by
  have : (K.nl : ℤ) ≤ 64 := by exact_mod_cast hK.nl
  exact (mul_le_mul_of_nonneg_right this hM).trans h

theorem qP_B (hK : K.Ok) (i j : ℕ) (hu : BV u) (hv : BV v) : B 2 2 (2 ^ 139) (qP (ringAr _) K i j u v) := by
  rw [qP_eq]
  exact (B.sum _ K.nl (M := 2 ^ 133) fun a _ => (((lP_B a i hu).mul (gP_B a j hv)).add ((gP_B a i hu).mul (lP_B a j hv))).mono
    (by decide) (by decide) (by norm_num)).mono le_rfl le_rfl (nl_le hK (by norm_num) (by norm_num))
theorem sP_B (hK : K.Ok) (i : ℕ) (hu : BV u) : B 2 2 (2 ^ 139) (sP (ringAr _) K i u) := by
  rw [sP_eq]
  exact (B.sum _ K.nl (M := 2 ^ 133) fun a _ => ((lP_B a i hu).mul (gP_B a i hu)).mono
    (by decide) (by decide) (by norm_num)).mono le_rfl le_rfl (nl_le hK (by norm_num) (by norm_num))

theorem last_le (hK : K.Ok) (a : ℕ) : |K.last a| ≤ 2 ^ 59 := by
  unfold Piece.last
  cases K.chi
  · change |(0 : ℤ)| ≤ _; norm_num
  · exact (dec_le hK.dat.a1).trans (pow_le_pow_right₀ (by norm_num) (by have := hK.dat.a2; omega))
theorem lastP_B (hK : K.Ok) (i : ℕ) (hu : BV u) : B 2 2 (2 ^ 62) (lastP (ringAr _) K i u) := by
  rw [lastP_eq]
  have c := fun a => B.int (n := n) _ (last_le hK a)
  have x := hu.1
  have y := hu.2.1
  have z := hu.2.2
  exact ((((((c _).mul (x.mul x)).add ((c _).mul (x.mul y))).add ((c _).mul (x.mul z))).add ((c _).mul (y.mul y))).add
    ((c _).mul (y.mul z))).add ((c _).mul (z.mul z)) |>.mono (by decide) (by decide) (by norm_num)

theorem pairP_B (hK : K.Ok) (i j : ℕ) (hu : BV u) (hv : BV v) : B 2 4 (2 ^ 208) (pairP (ringAr _) K i j u v) := by
  rw [pairP_eq]
  exact ((hu.hP (hc := pr_c K i j) (W := K.D.W) (e := K.prD i j) hK.dat.a1 hK.dat.a2 hv (bc_ptD K i) (bc_ptD K j)).sub
    ((B.int _ (pw_abs 63).le).mul (qP_B hK i j hu hv))).mono (by decide) (by decide) (by norm_num)

theorem ownP_B (hK : K.Ok) (i : ℕ) (hu : BV u) : B 2 4 (2 ^ 211) (ownP (ringAr _) K i u) := by
  rw [ownP_eq]
  have hn : (K.n : ℤ) ≤ 32 := by exact_mod_cast hK.n
  refine ((hu.ptP hK.dat.a1 hK.dat.a2 (bc_ptD K i) hK.dat.r hK.dat.l (K.diD i)).add
    (B.sum _ K.n (lo := 2) (hi := 4) (M := 2 ^ 205) fun j _ => ?_)).mono (by decide) (by decide)
      ((add_le_add_right (mul_le_mul_of_nonneg_right hn (by norm_num)) _).trans (by norm_num))
  split_ifs
  · exact hu.zP (pr_c K i j) hK.dat.a1 hK.dat.a2 BV.zero (bc_ptD K i) (bc_ptD K j)
  · exact BV.zero.zP (pr_c K j i) hK.dat.a1 hK.dat.a2 hu (bc_ptD K j) (bc_ptD K i)
  · exact B.zero (by norm_num)

theorem oneP_B (hK : K.Ok) (i : ℕ) (hu : BV u) : B 2 4 (2 ^ 212) (oneP (ringAr _) K i u) := by
  rw [oneP_eq]
  exact (((ownP_B hK i hu).sub ((B.int _ (pw_abs 63).le).mul (sP_B hK i hu))).sub
    ((B.int _ (pw_abs 137).le).mul (lastP_B hK i hu))).mono (by decide) (by decide) (by norm_num)

/-! ### The checks -/

theorem mix_sound (hK : K.Ok) {i j : ℕ} (h : K.mixOk i j = true) {u v : V3 ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hx : ∀ k, |six u v k| ≤ ρ) : |pairP (ringAr ℝ) K i j u v| ≤ 1077 * 2 ^ 144 * ρ ^ 2 := by
  let U : V3 (MvPolynomial (Fin 6) ℤ) := ⟨X 0, X 1, X 2⟩
  let V : V3 (MvPolynomial (Fin 6) ℤ) := ⟨X 3, X 4, X 5⟩
  have hU : BV U := ⟨B.var _, B.var _, B.var _⟩
  have hV : BV V := ⟨B.var _, B.var _, B.var _⟩
  have b := pairP_B hK i j hU hV
  have e : pairP intAr K i j (at3 216 17 36 44) (at3 216 75 193 269)
      = eval (fun i => (2 : ℤ) ^ (216 * g6 i)) (pairP (ringAr _) K i j U V) := by
    rw [intAr_eq, map_pairP]
    congr 1 <;> simp [V3.map, at3, U, V, g6, pw_cast]
  have r : pairP (ringAr ℝ) K i j u v = aeval (six u v) (pairP (ringAr _) K i j U V) := by
    have := map_pairP (aeval (six u v) : MvPolynomial (Fin 6) ℤ →ₐ[ℤ] ℝ).toRingHom K i j U V
    refine Eq.trans ?_ this.symm
    congr 1 <;> simp [V3.map, U, V, six]
  rw [r]
  have hk : small 216 145 1077 _ = true := h
  rw [e] at hk
  have := aeval_small (t := 145) (w := 216) good6 (M := 2 ^ 208) (by exact_mod_cast b) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hk h0 h1 hx
  simpa using this

theorem one_sound (hK : K.Ok) {i : ℕ} (h : K.oneOk i = true) {u : V3 ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hx : ∀ k, |three u k| ≤ ρ) : |oneP (ringAr ℝ) K i u| ≤ 101 * 2 ^ 144 * ρ ^ 2 := by
  let U : V3 (MvPolynomial (Fin 3) ℤ) := ⟨X 0, X 1, X 2⟩
  have hU : BV U := ⟨B.var _, B.var _, B.var _⟩
  have b := oneP_B hK i hU
  have e : oneP intAr K i (at3 216 1 5 25) = eval (fun i => (2 : ℤ) ^ (216 * g3 i)) (oneP (ringAr _) K i U) := by
    rw [intAr_eq, map_oneP]
    congr 1
    simp [V3.map, at3, U, g3, pw_cast]
  have r : oneP (ringAr ℝ) K i u = aeval (three u) (oneP (ringAr _) K i U) := by
    have := map_oneP (aeval (three u) : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] ℝ).toRingHom K i U
    refine Eq.trans ?_ this.symm
    congr 1
    simp [V3.map, U, three]
  rw [r]
  have hk : small 216 145 101 _ = true := h
  rw [e] at hk
  have := aeval_small (t := 145) (w := 216) good3 (M := 2 ^ 212) (by exact_mod_cast b) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hk h0 h1 hx
  simpa using this

theorem mix_le (hK : K.Ok) {i j : ℕ} (h : K.mixOk i j = true) {u v : V3 ℝ} (h1 : nn u + nn v ≤ 1) :
    |pairP (ringAr ℝ) K i j u v| ≤ 1077 * 2 ^ 144 * (nn u + nn v) := by
  have n0 := add_nonneg (nn_nonneg u) (nn_nonneg v)
  have := mix_sound hK h (u := u) (v := v) (ρ := √(nn u + nn v)) (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1) (fun k => by
    refine Real.abs_le_sqrt ?_
    have := sq_nonneg u.x; have := sq_nonneg u.y; have := sq_nonneg u.z
    have := sq_nonneg v.x; have := sq_nonneg v.y; have := sq_nonneg v.z
    fin_cases k <;> simp [six, nn] <;> linarith)
  rwa [Real.sq_sqrt n0] at this

theorem one_le (hK : K.Ok) {i : ℕ} (h : K.oneOk i = true) {u : V3 ℝ} (h1 : nn u ≤ 1) :
    |oneP (ringAr ℝ) K i u| ≤ 101 * 2 ^ 144 * nn u := by
  have := one_sound hK h (u := u) (ρ := √(nn u)) (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1) (fun k => by
    refine Real.abs_le_sqrt ?_
    have := sq_nonneg u.x; have := sq_nonneg u.y; have := sq_nonneg u.z
    fin_cases k <;> simp [three, nn] <;> linarith)
  rwa [Real.sq_sqrt (nn_nonneg u)] at this

theorem allB_succ (f : ℕ → Bool) (n : ℕ) : allB f (n + 1) = (allB f n && f n) := by
  change Bool.rec (motive := fun _ => Bool) false (f n) (allB f n) = _
  cases allB f n <;> rfl
theorem allB_iff {f : ℕ → Bool} {n : ℕ} (h : allB f n = true) : ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [allB_succ, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with c | rfl
    · exact ih h.1 k c
    · exact h.2

end Net
