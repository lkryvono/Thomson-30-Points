module
public import T30.R5.Slot
public import T30.R5.Range
public import T30.Net.Cut

@[expose] public section

/-! The scalar inequality of a class for one centre, and the interval cleared by a certificate. -/
noncomputable section
namespace Net
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option Elab.async false
open Finset T30.Ball T30.Ball.Cert CAP CAP.BallPSD
open scoped RealInnerProductSpace
variable {n : ℕ} {Z : Cert}

/-- The charts of a class prove its scalar inequality. -/
theorem scalar_sound {T : Table} {D : Dat} {k : ℕ} (ok : rowOK T D k = true)
    (hg : T.g ≤ 1073741824) (hv : T.V ≤ 2^84)
    {s : ℝ} (hs1 : ((T.row k).S : ℝ) ≤ 2^30*s) (hs2 : 2^30*s < (T.row k).S+2) :
    SlotOK T.gamma T.radius (fun j => wt (CAP.slot 484 D.b k) j) s
      ((T.row k).lo/(10:ℝ)^11) ((T.row k).hi/(10:ℝ)^11) := by
  intro r q L hr lo hi hq hL hR hp
  obtain ⟨hs,hS,d,neg,hd,h0,h1,e⟩ := row_data ok hs1 hs2 lo hi hq hL hR hp
  simp only [sideOK,Bool.and_eq_true,decide_eq_true_eq] at hd
  obtain ⟨⟨⟨hf,_⟩,_⟩,hc⟩ := hd
  unfold Table.radius at hR
  let t := q-(r-s)^2
  let δ := (T.V:ℝ)-(16777216+d.F)*(2^30*(r-s))^2
  have ht : 0 ≤ 2^84*t := by unfold t; linarith only [hq]
  have hw : 2^84*t ≤ δ := by unfold t δ; linarith only [e,hR]
  obtain ⟨x,⟨a,b⟩,eu⟩ := Bern.along (Or.inr ⟨ht,hw⟩)
  let w := 1073741824*x
  have h : w*δ=1073741824*(2^84*t) := by unfold w; rw [eu]; ring
  have E := cover_sound hg hv hf hS hs (u := r-s) (by linarith only [hr]) hs1 hs2 h
    _ _ _ _ _ hc (by split <;> rename_i hh <;> simpa [hh] using h0)
    (by split <;> rename_i hh <;> simpa [hh] using h1)
    (by unfold w; push_cast; positivity) (by unfold w; push_cast; linarith only [b]) L e
    (by unfold t; linarith only [hR])
  rw [show (r-s)^2+t=q by unfold t; ring, show s+(r-s)=r by ring] at E
  exact E

/-- All kernel checks of a cleared interval. `xc b` are the coordinates of the centre `b < m`. -/
structure Cert.Checks (Z : Cert) (xc : ℕ → ℕ) (m : ℕ) : Prop where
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
  /-- a centre that is not the minimizer: its force and its energy -/
  move : Z.still = true ∧ Z.K.c0 = 0 ∨ Z.still = false ∧ (∀ k < Z.nc, Z.cubeOk k = true) ∧ (∀ i < Z.K.n, Z.forceOk i = true) ∧ Z.nuOk = true ∧ Z.energyOk = true

theorem Cert.Checks.piece {xc : ℕ → ℕ} {m : ℕ} (h : Z.Checks xc m) :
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

theorem inj_of_chord (hn : Z.K.n = n) {C : Config n} (hc : ∀ i : Fin n, Close (Z.K.xP i) (C i)) (h : ∀ i < Z.K.n, Z.chordOk i = true)
    (hk : ∀ k < Z.nc, Z.cubeOk k = true) : Function.Injective C := by
  have key : ∀ i j : Fin n, i < j → C i ≠ C j := fun i j hij e => by
    obtain ⟨k1, k2, _⟩ := chord_sound hn hc hij (h i (by rw [hn]; exact i.isLt))
    have z := hk _ k1
    simp only [Cert.cubeOk, Bool.and_eq_true] at z
    have z1 : (0 : ℝ) < Z.S (Z.K.cls i j) := by exact_mod_cast Nat.blt_eq.mp z.1
    rw [T30.Ball.chord, e, sub_self, norm_zero, mul_zero] at k2
    linarith
  intro i j e
  rcases lt_trichotomy i j with c | c | c
  · exact absurd e (key i j c)
  · exact c
  · exact absurd e.symm (key j i c)

/-- **An interval cleared by its certificate.** The centre `C a` is near the packed coordinates; it is the minimizer `X`,
or it is any unit configuration whose force and energy pass the checks. -/
theorem Cert.Checks.clear {xc : ℕ → ℕ} {m : ℕ} (h : Z.Checks xc m) (hn : Z.K.n = n) {num : ℕ → ι} (hC : ∀ b i, ‖C b i‖ = 1)
    (hc : ∀ i : Fin n, Close (Z.K.xP i) (C a i)) (hb : ∀ b < m, ∀ i : Fin n, Close (xPt (xc b) i) (C (num b) i))
    (hs : Z.still = true → C a = X ∧ stationary X) (hE : Z.still = false → 2 ^ 64 * energy X ≤ Z.eU) :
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
  rcases h.move with ⟨m1, m2⟩ | ⟨hst, m1, m2, m3, m4⟩
  · obtain ⟨e, st⟩ := hs m1
    refine clear_of_pos (c0 := (Z.K.c0 : ℝ) / 2 ^ 171) (φ := 0) (hC a) g0 le_rfl (by rw [e]; exact stationary_force st) (by rw [m2, e]; simp) (Or.inl e) slots ?_
    exact hp.pos hn (hC a) hc R3 R2 c0 (by rw [mul_zero, mul_zero]; exact nu0) fns
  · obtain ⟨e1, e2⟩ := energy_sound hn hc (inj_of_chord hn hc h.chord m1) h.chord m4 (hE hst)
    have m3 : 216 * 2 ^ 117 * (2 ^ 30 + Z.T.g) ≤ Z.K.nu := Nat.le_of_ble_eq_true m3
    have m3 : (216 * 2 ^ 117 * (2 ^ 30 + Z.T.g) : ℝ) ≤ Z.K.nu := by exact_mod_cast m3
    refine clear_of_pos (c0 := (Z.K.c0 : ℝ) / 2 ^ 171) (φ := 216 / 2 ^ 24) (hC a) g0 (by positivity) (force_sound hn n32 hc (hC a) h.chord m1 m2) e1 (Or.inr e2) slots ?_
    refine hp.pos hn (hC a) hc R3 R2 c0 (le_trans (le_of_eq ?_) m3) fns
    unfold Table.gamma
    ring

end Net
