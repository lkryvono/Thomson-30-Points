module
public import T30.TwoStep
public import T30.TwoStripSound
public import T30.Separation30
public import T30.SpreadPlane
public import T30.PlaneC0
public import T30.PlaneC1
public import T30.PlaneC2
public import T30.PlaneC3
public import T30.PlaneC4
public import T30.PlaneC5
public import T30.PlaneC6
public import T30.PlaneC7

@[expose] public section

namespace T30.Two
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def planeC : Series := ⟨planeCS, planeCP, planeCW⟩
theorem planeCGood : planeC.OK := by
  constructor <;> decide +kernel

theorem planeCMinorant {Y : Config} (hy : admissible Y) (sep : Separated Y)
    (i j : Label) (ij : i ≠ j) : hs 17 planeC.p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹ := by
  have t := sep i j ij
  rw [chord] at t
  change hs 17 (coefs planeCS planeCP) _ ≤ _
  rw [hs_serD _ _ 17 rfl,inner_eq_chord hy.2]
  refine (resid_sound (X := 1113877103911668754551067286547922686741510866027480451801560673315252726369306002564920119950530126899082595110740822097336109551117050292542153642510306198303709637294986560078826707091456) (H := 556938551955834377275533643273961343370755433013740225900780336657626363184653001282460059975265063449541297555370411048668054775558525146271076821255153099151854818647493280039413353545728) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) planeCres (chord_pos hy ij) ?_ ?_).le
  · push_cast; linarith
  · simp only [last]; push_cast; linarith [chord_le hy.2 i j]

theorem nC0Good : NodeOK nC0 := by
  apply NodeOK.stripped (ss := [nC0r0])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC0r0ok, by decide +kernel⟩

theorem nC1Good : NodeOK nC1 := by
  apply NodeOK.stripped (ss := [nC1r0])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC1r0ok, by decide +kernel⟩
theorem nC1step : stepOK nC1 nC0 (530/1000) (2807/1000000) (4926779465637/2^60)
    (7604) 32768 30810 (8950) 32768 30810 = true := by decide +kernel

theorem nC2Good : NodeOK nC2 := by
  apply NodeOK.stripped (ss := [nC2r0, nC2r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC2r0ok, by decide +kernel, nC2r1ok, by decide +kernel⟩
theorem nC2step : stepOK nC2 nC1 (530/1000) (2809/1000000) (4933927578966/2^60)
    (6268) 32768 30937 (7604) 32768 30810 = true := by decide +kernel

theorem nC3Good : NodeOK nC3 := by
  apply NodeOK.stripped (ss := [nC3r0, nC3r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC3r0ok, by decide +kernel, nC3r1ok, by decide +kernel⟩
theorem nC3step : stepOK nC3 nC2 (530/1000) (2834/1000000) (5023509579873/2^60)
    (4955) 32768 31066 (6268) 32768 30937 = true := by decide +kernel

theorem nC4Good : NodeOK nC4 := by
  apply NodeOK.stripped (ss := [nC4r0, nC4r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC4r0ok, by decide +kernel, nC4r1ok, by decide +kernel⟩
theorem nC4step : stepOK nC4 nC3 (530/1000) (2812/1000000) (5023509579873/2^60)
    (3705) 32768 31197 (4955) 32768 31066 = true := by decide +kernel

theorem nC5Good : NodeOK nC5 := by
  apply NodeOK.stripped (ss := [nC5r0, nC5r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC5r0ok, by decide +kernel, nC5r1ok, by decide +kernel⟩
theorem nC5step : stepOK nC5 nC4 (530/1000) (2842/1000000) (5052332617489/2^60)
    (2462) 32768 31329 (3705) 32768 31197 = true := by decide +kernel

theorem nC6Good : NodeOK nC6 := by
  apply NodeOK.stripped (ss := [nC6r0, nC6r1, nC6r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC6r0ok, by decide +kernel, nC6r1ok, by decide +kernel, nC6r2ok, by decide +kernel⟩
theorem nC6step : stepOK nC6 nC5 (530/1000) (2854/1000000) (5095797758212/2^60)
    (1184) 32768 31463 (2462) 32768 31329 = true := by decide +kernel

theorem nC7Good : NodeOK nC7 := by
  apply NodeOK.stripped (ss := [nC7r0, nC7r1, nC7r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC7r0ok, by decide +kernel, nC7r1ok, by decide +kernel, nC7r2ok, by decide +kernel⟩
theorem nC7step : stepOK nC7 nC6 (530/1000) (2870/1000000) (5154020294195/2^60)
    (523) 32768 31599 (1184) 32768 31463 = true := by decide +kernel

theorem planeCExclude {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U)
    {n : V} (hn : ‖n‖ = 1) {H : ℝ} (top : ∀ i, ⟪n,Y i⟫ ≤ H)
    (a : Fin 3 → Label) (inj : Function.Injective a) (onA : ∀ j, ⟪n,Y (a j)⟫ = H)
    (side : ∀ j, 530/1000 ≤ ‖Y (a j) - Y (a (j+1))‖) (spread : Spread Y a H)
    (lo : ((47859 : ℝ) / 57941) ≤ H) (hi : H ≤ ((42273 : ℝ) / 50505)) : False := by
  have sp := separation30 hy hu
  have sep : ∀ i j, i ≠ j → 530/1000 ≤ ‖Y i - Y j‖ := by
    intro i j ij
    have := sp i j ij
    rw [chord] at this
    linarith
  have side' : ∀ j, ((530/1000 : ℚ) : ℝ) ≤ ‖Y (a j) - Y (a (j+1))‖ := by
    push_cast; exact side
  rcases le_total H ((84900 : ℝ) / 102589) with hi1 | lo1
  · refine step hy hu sep hn a inj top onA side' nC1Good nC0Good planeCGood (planeCMinorant hy.1 sp)
      nC1side nC0side ?_ nC1step lo hi1
    intro X eq
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq)⟩
  rcases le_total H ((75828 : ℝ) / 91453) with hi2 | lo2
  · refine step hy hu sep hn a inj top onA side' nC2Good nC1Good planeCGood (planeCMinorant hy.1 sp)
      nC2side nC1side ?_ nC2step lo1 hi2
    intro X eq
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq)⟩
  rcases le_total H ((46176 : ℝ) / 55585) with hi3 | lo3
  · refine step hy hu sep hn a inj top onA side' nC3Good nC2Good planeCGood (planeCMinorant hy.1 sp)
      nC3side nC2side ?_ nC3step lo2 hi3
    intro X eq
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq)⟩
  rcases le_total H ((85164 : ℝ) / 102325) with hi4 | lo4
  · refine step hy hu sep hn a inj top onA side' nC4Good nC3Good planeCGood (planeCMinorant hy.1 sp)
      nC4side nC3side ?_ nC4step lo3 hi4
    intro X eq
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq)⟩
  rcases le_total H ((231921 : ℝ) / 278129) with hi5 | lo5
  · refine step hy hu sep hn a inj top onA side' nC5Good nC4Good planeCGood (planeCMinorant hy.1 sp)
      nC5side nC4side ?_ nC5step lo4 hi5
    intro X eq
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq)⟩
  rcases le_total H ((42780 : ℝ) / 51207) with hi6 | lo6
  · refine step hy hu sep hn a inj top onA side' nC6Good nC5Good planeCGood (planeCMinorant hy.1 sp)
      nC6side nC5side ?_ nC6step lo5 hi6
    intro X eq
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq)⟩
  refine step hy hu sep hn a inj top onA side' nC7Good nC6Good planeCGood (planeCMinorant hy.1 sp)
    nC7side nC6side ?_ nC7step lo6 hi
  intro X eq
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq),
    mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq)⟩
end T30.Two
