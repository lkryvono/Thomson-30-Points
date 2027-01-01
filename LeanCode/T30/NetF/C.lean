module
public import T30.NetF.B
public import T30.Net.Join

@[expose] public section

/-! The interval cleared by a form piece, and the ball of the minimizer for every position of the copy. -/
noncomputable section
namespace Net
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option Elab.async false
open Finset T30.Ball T30.Ball.Cert CAP CAP.BallPSD
open scoped RealInnerProductSpace
variable {n : ℕ} {Z : Cert} {W : Cells} {ι : Type} {C : ι → Config n} {a : ι} {X : Config n}

/-- `Y` is not in a ball around a copy of the minimizer, or it is congruent to the minimizer. -/
def BallOut (X : Config n) (sep B : ℝ) : Prop :=
  ∀ Y : Config n, admissible Y → stationary Y → energy Y ≤ energy X → Far sep Y →
    ∀ (τ : Equiv.Perm (Fin n)) (Q : V ≃ₗᵢ[ℝ] V), mass (Y - Q ∘ X ∘ τ) ≤ B → Congruent Y X

/-- The inner certificate of the minimizer gives its ball in every position: the nearest copy is the centre of the certificate. -/
theorem ballOut_of_checks {xc : ℕ → ℕ} {m : ℕ} (h : Z.Checks xc m) (nl : Z.K.nl = 0) (hn : Z.K.n = n) (hX : ∀ i, ‖X i‖ = 1)
    (hc : ∀ i : Fin n, Close (Z.K.xP i) (X i)) (st : Z.still = true) (sX : stationary X) (lo : Z.lo = 0) :
    BallOut X (Z.sep / 10 ^ 11) (Z.hi / 2 ^ 34) := by
  intro Y hy sy le far τ Q hm
  have h' : Z.Checks xc 0 := { h with fns := fun a ha => absurd ha (by omega) }
  have cl : Clear X (fun _ : Unit => X) (Z.sep / 10 ^ 11) () (Z.lo / 2 ^ 34) (Z.hi / 2 ^ 34) :=
    h'.clear hn (num := fun _ => ()) (fun _ => hX) hc (fun b hb => absurd hb (Nat.not_lt_zero b)) (fun _ => ⟨rfl, sX⟩)
      fun s => absurd (st.symm.trans s) (by decide)
  obtain ⟨u, σ, P, rv, all⟩ := exists_nearest (ι := Unit) (C := fun _ => X) (fun _ => hX) hy sy le far ()
  have near := all () τ Q.symm
  have e : mass (Q.symm ∘ Y - X ∘ τ) = mass (Y - Q ∘ X ∘ τ) := by
    rw [← mass_map Q]
    congr 1
    funext i
    simp
  rw [e] at near
  exact (cl _ rv (by rw [lo, Nat.cast_zero, zero_div]; exact sum_nonneg fun _ _ => sq_nonneg _) (near.trans hm)).of_turned

/-- All kernel checks of a form piece. -/
structure Cert.Forms (Z : Cert) (W : Cells) (xc : ℕ → ℕ) (m : ℕ) : Prop where
  size : Z.sizeOk = true
  mix : ∀ i < Z.K.n, Z.K.rowOk i = true
  one : ∀ i < Z.K.n, Z.K.oneOk i = true
  lin : Z.K.linOk = true
  fin : Z.K.endOk = true
  psd : check Z.P Z.K.D.rows Z.cols = true
  chord : ∀ i < Z.K.n, Z.chordOk i = true
  cls : ∀ k < Z.nc, Z.classOk k = true
  shape : Z.shapeOk = true
  wsize : W.sizeOk = true
  planes : ∀ j < W.m, W.planeOk Z xc m j = true
  combs : ∀ k < W.ne, W.combOk Z k = true
  dirs : ∀ k < W.nd, W.dirOk k = true
  shells : ∀ k < W.ns, W.shellOk Z k = true
  chain : W.chainOk Z = true
  /-- a centre that is not the minimizer: its force and its energy -/
  move : Z.still = true ∨ Z.still = false ∧ (∀ k < Z.nc, Z.cubeOk k = true) ∧ (∀ i < Z.K.n, (Z.rows W).bend W.m i = true) ∧ W.gapOk Z = true

theorem Cert.Forms.piece {xc : ℕ → ℕ} {m : ℕ} (h : Z.Forms W xc m) :
    Z.K.Core Z.P Z.cols ∧ 3 * Z.hi ≤ 2 ^ 34 ∧ (Z.hi : ℤ) ≤ Z.K.D.R2 * 2 ^ 18 ∧ Z.T.V = Z.hi * 2 ^ 51 ∧ Z.T.g ≤ 1073741824 := by
  have s := h.size
  simp only [Cert.sizeOk, Bool.and_eq_true] at s
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := s
  have b : ∀ {a b : ℕ}, Nat.beq a b = true → a = b := Nat.eq_of_beq_eq_true
  have l : ∀ {a b : ℕ}, Nat.ble a b = true → a ≤ b := Nat.le_of_ble_eq_true
  have ab : ∀ {z : ℤ}, Int.natAbs z ≤ 2 ^ 20 → |z| ≤ 2 ^ 20 := fun {z} h => by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  rw [Int.ble'_eq_true, pw_cast] at s11
  refine ⟨⟨⟨⟨l s1, l s2, ab (l s3), ab (l s4)⟩, l s5, l s6⟩, b s7, ?_, h.mix, h.one, h.lin, h.fin, h.psd⟩, l s10, s11, b s12, l s13⟩
  have := b s8
  have := b s9
  cases hW : Z.K.D.W
  simp_all

theorem Cells.gap_sound (hn : Z.K.n = n) {X : Config n} (hc : ∀ i : Fin n, Close (Z.K.xP i) (X i)) (hC : Function.Injective X)
    (h : ∀ i < Z.K.n, Z.chordOk i = true) (he : W.gapOk Z = true) {E : ℝ} (hE : 2 ^ 64 * E ≤ Z.eU) :
    (W.gap : ℝ) / 2 ^ 68 ≤ (1 + 2 * Z.T.gamma) * (energy X - E) ∧ 0 < (W.gap : ℝ) / 2 ^ 68 := by
  unfold Cells.gapOk at he
  simp only [Bool.and_eq_true, Int.ble'_eq_true, pw_cast] at he
  obtain ⟨h2, h1⟩ := he
  have h1 : W.gap * 2 ^ 26 ≤ ((2 ^ 30 + 2 * Z.T.g : ℕ) : ℤ) * ((Z.lowSum : ℤ) - (Z.eU : ℤ)) := h1
  have h1 : (W.gap : ℝ) * 2 ^ 26 ≤ (2 ^ 30 + 2 * Z.T.g) * ((Z.lowSum : ℝ) - Z.eU) := by exact_mod_cast h1
  have h2 : (1 : ℝ) ≤ W.gap := by exact_mod_cast h2
  have L := energy_low hn hc hC h
  refine ⟨?_, by positivity⟩
  have g0 : (0 : ℝ) ≤ 2 ^ 30 + 2 * Z.T.g := by positivity
  have := mul_le_mul_of_nonneg_left (show (Z.lowSum : ℝ) - Z.eU ≤ 2 ^ 64 * (energy X - E) by linarith) g0
  rw [div_le_iff₀ (by positivity)]
  unfold Table.gamma
  refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < 2 ^ 26)
  refine h1.trans (this.trans (le_of_eq ?_))
  ring

/-- **An interval cleared by a form piece.** -/
theorem Cert.Forms.clear {xc : ℕ → ℕ} {m : ℕ} (h : Z.Forms W xc m) (hn : Z.K.n = n) {num : ℕ → ι} (hC : ∀ b i, ‖C b i‖ = 1)
    (hc : ∀ i : Fin n, Close (Z.K.xP i) (C a i)) (hb : ∀ b < m, ∀ i : Fin n, Close (xPt (xc b) i) (C (num b) i))
    (h0 : C (num 0) = X) (hs : Z.still = true → C a = X ∧ stationary X) (hE : 2 ^ 64 * energy X ≤ Z.eU)
    (out : BallOut X (Z.sep / 10 ^ 11) (W.ball / 2 ^ 34)) :
    Clear X C (Z.sep / 10 ^ 11) a (W.lo / 2 ^ 34) (Z.hi / 2 ^ 34) := by
  obtain ⟨hp, h3, hR, hV, hg⟩ := h.piece
  have n32 : n ≤ 32 := hn ▸ hp.ok.n
  have rad : Z.T.radius = Z.hi / 2 ^ 34 := by
    unfold Table.radius; rw [hV]; push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  have h3' : 3 * (Z.hi : ℝ) ≤ 2 ^ 34 := by exact_mod_cast h3
  have g0 : 0 ≤ Z.T.gamma := by unfold Table.gamma; positivity
  have g1' : Z.T.gamma ≤ 1 := by
    unfold Table.gamma
    rw [div_le_one (by norm_num)]
    exact_mod_cast hg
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
  intro Y rv hl hh
  by_contra neq
  have g1 : 0 < 1 + 2 * Z.T.gamma := by linarith
  have en := mul_le_mul_of_nonneg_left rv.low g1.le
  rcases (sum_nonneg fun _ _ => sq_nonneg _ : 0 ≤ mass (Y - C a)).eq_or_lt with z0 | hp0
  · have e : Y = C a := funext fun i => by
      have e := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp z0.symm i (mem_univ i)
      exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (two_ne_zero)).mp e))
    rcases h.move with st | ⟨_, m1, _, m3⟩
    · exact neq (by rw [e, (hs st).1]; exact ⟨LinearIsometryEquiv.refl ℝ V, Equiv.refl _, fun i => rfl⟩)
    · obtain ⟨e1, e2⟩ := Cells.gap_sound hn hc (inj_of_chord hn hc h.chord m1) h.chord m3 hE
      rw [e] at en
      linarith
  have ds : ∀ i, ‖C a i + (Y - C a) i‖ = 1 := fun i => by rw [Pi.sub_apply, add_sub_cancel]; exact rv.adm.2 i
  have cell : Cell C a (Y - C a) := fun b τ Q => by rw [sub_sub_sub_cancel_right]; exact rv.near b τ Q
  have up := polSum_upper (hC a) rv.adm rv.stat hh rv.far Z.K.wf slots
  have low := form_low hp h.shape hn (hC a) hc R3 R2 ds rv.gauge hp0 hh
  have h1 : √(mass (Y - C a)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  have rows := fun j (hj : j < W.m) => plane_row hn n32 hC hc hb (h.planes j hj) h1 cell fun τ Q => by
    rw [sub_sub_sub_cancel_right, h0]
    by_contra! c
    exact neq (out Y rv.adm rv.stat rv.low rv.far τ Q c.le)
  have t34 : (0:ℝ) < 2 ^ 34 := by positivity
  obtain ⟨k, hk, k1, k2⟩ := chain_sound h.chain (t := 2 ^ 34 * mass (Y - C a))
    (by rw [div_le_iff₀ t34] at hl; linarith) (by rw [le_div_iff₀ t34] at hh; linarith)
  have sh := fun {Φ : ℝ} => shell_sound (Φ := Φ) hn h.wsize h.dirs h.combs rows (h.shells k hk)
    (by rw [div_le_iff₀ t34]; linarith) (by rw [le_div_iff₀ t34]; linarith)
  rcases h.move with st | ⟨st, m1, m2, m3⟩
  · obtain ⟨e, sX⟩ := hs st
    have f0 := dotC_le (force (C a)) (Y - C a) le_rfl (by rw [e]; exact stationary_force sX)
    rw [zero_mul] at f0
    have f0 := abs_nonpos_iff.mp f0
    have s := sh (Φ := 0) (Or.inl ⟨st, le_rfl⟩)
    rw [f0, e] at up
    rw [e] at low s
    linarith
  · obtain ⟨e1, e2⟩ := Cells.gap_sound hn hc (inj_of_chord hn hc h.chord m1) h.chord m3 hE
    have B := bend_sound (Z := Z.rows W) hn n32 hc (hC a) h.chord m1 m2
    have g : (Z.rows W).T.gamma = Z.T.gamma := rfl
    rw [g] at B
    have f := (abs_le.mp (dotC_le _ (Y - C a) (by positivity) B)).1
    have sp : dotC ((1 + Z.T.gamma) • force (C a) + (Z.rows W).K.grad W.m) (Y - C a) =
        (1 + Z.T.gamma) * dotC (force (C a)) (Y - C a) + dotC ((Z.rows W).K.grad W.m) (Y - C a) := by
      unfold dotC
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left]
    rw [sp] at f
    have r0 := Real.sqrt_nonneg (mass (Y - C a))
    have b27 : (1 + Z.T.gamma) * (216 / 2 ^ 24) * √(mass (Y - C a)) ≤ 27 / 2 ^ 20 * √(mass (Y - C a)) := by
      refine mul_le_mul_of_nonneg_right ?_ r0
      linarith
    have s := sh (Φ := (1 + 2 * Z.T.gamma) * (energy (C a) - energy X) + (1 + Z.T.gamma) * dotC (force (C a)) (Y - C a))
      (Or.inr ⟨st, by linarith⟩)
    linarith

/-! ### The centres of the net -/

variable {xc : ℕ → ℕ} {m al eU : ℕ}

/-- A passed form piece clears its interval in the net. -/
theorem Cert.Forms.at (h : Z.Forms W xc (m + 1)) (r : Ref (xc 0) eU X) (f : Frames n m xc al) (hn : Z.K.n = n)
    (a : Fin (m + 1)) (hx : Z.K.xs = xc a) (hs : Z.still = true → a = 0) (he : eU ≤ Z.eU)
    (out : BallOut X (Z.sep / 10 ^ 11) (W.ball / 2 ^ 34)) :
    Clear X (centres X xc) (Z.sep / 10 ^ 11) a (W.lo / 2 ^ 34) (Z.hi / 2 ^ 34) := by
  have num : ∀ b < m + 1, ((Fin.ofNat (m + 1) b : Fin (m + 1)) : ℕ) = b := fun b hb => Nat.mod_eq_of_lt hb
  refine h.clear hn (num := fun b => Fin.ofNat (m + 1) b) (fun b i => (centres_close r f b i).1) (fun i => ?_) (fun b hb i => ?_) ?_ (fun s => ?_) ?_ out
  · have := (centres_close r f a i).2
    rw [← hx] at this
    exact this
  · have := (centres_close r f (Fin.ofNat (m + 1) b) i).2
    rwa [num b hb] at this
  · rfl
  · rw [hs s]
    exact ⟨rfl, r.stat⟩
  · exact r.low.trans (by exact_mod_cast he)

/-- The ball of the minimizer from its inner certificate. -/
theorem Cert.Checks.ballOut (h : Z.Checks xc m) (r : Ref (xc 0) eU X) (nl : Z.K.nl = 0) (hn : Z.K.n = n) (hx : Z.K.xs = xc 0)
    (st : Z.still = true) (lo : Z.lo = 0) : BallOut X (Z.sep / 10 ^ 11) (Z.hi / 2 ^ 34) :=
  ballOut_of_checks h nl hn r.unit (fun i => by have := r.near i; rw [← hx] at this; exact this) st r.stat lo

theorem BallOut.mono {sep B B' : ℝ} (h : BallOut X sep B) (le : B' ≤ B) : BallOut X sep B' :=
  fun Y a b c d τ Q e => h Y a b c d τ Q (e.trans le)

end Net
