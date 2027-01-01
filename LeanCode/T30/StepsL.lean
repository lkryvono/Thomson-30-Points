module
public import T30.LongStep
public import T30.TwoStripSound
public import T30.Separation30
public import T30.SpreadPlane
public import T30.PlaneL0
public import T30.PlaneL1
public import T30.PlaneL2
public import T30.PlaneL3
public import T30.PlaneL4
public import T30.PlaneL5

@[expose] public section

namespace T30.Two
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def planeL : Series := ⟨planeLS, planeLP, planeLW⟩
theorem planeLGood : planeL.OK := by
  constructor <;> decide +kernel

theorem planeLMinorant {Y : Config} (hy : admissible Y) (sep : Separated Y)
    (i j : Label) (ij : i ≠ j) : hs 17 planeL.p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹ := by
  have t := sep i j ij
  rw [chord] at t
  change hs 17 (coefs planeLS planeLP) _ ≤ _
  rw [hs_serD _ _ 17 rfl,inner_eq_chord hy.2]
  refine (resid_sound (X := 1113877103911668754551067286547922686741510866027480451801560673315252726369306002564920119950530126899082595110740822097336109551117050292542153642510306198303709637294986560078826707091456) (H := 556938551955834377275533643273961343370755433013740225900780336657626363184653001282460059975265063449541297555370411048668054775558525146271076821255153099151854818647493280039413353545728) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) planeLres (chord_pos hy ij) ?_ ?_).le
  · push_cast; linarith
  · simp only [last]; push_cast; linarith [chord_le hy.2 i j]

theorem nL0Good : NodeOK nL0 := by
  apply NodeOK.stripped (ss := [nL0r0, nL0r1, nL0r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL0r0ok, by decide +kernel, nL0r1ok, by decide +kernel, nL0r2ok, by decide +kernel⟩

theorem nL1Good : NodeOK nL1 := by
  apply NodeOK.stripped (ss := [nL1r0, nL1r1, nL1r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL1r0ok, by decide +kernel, nL1r1ok, by decide +kernel, nL1r2ok, by decide +kernel⟩
theorem nL1step : longStepOK nL1 nL0 (10858/10000) (1050/1000000) (737754470798/2^60)
    (2141) 32768 65018 (3446) 32768 65018 = true := by decide +kernel

theorem nL2Good : NodeOK nL2 := by
  apply NodeOK.stripped (ss := [nL2r0, nL2r1, nL2r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL2r0ok, by decide +kernel, nL2r1ok, by decide +kernel, nL2r2ok, by decide +kernel⟩
theorem nL2step : longStepOK nL2 nL1 (10858/10000) (1036/1000000) (718154805220/2^60)
    (1891) 32768 65122 (2141) 32768 65018 = true := by decide +kernel

theorem nL3Good : NodeOK nL3 := by
  apply NodeOK.stripped (ss := [nL3r0, nL3r1, nL3r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL3r0ok, by decide +kernel, nL3r1ok, by decide +kernel, nL3r2ok, by decide +kernel⟩
theorem nL3step : longStepOK nL3 nL2 (10858/10000) (1035/1000000) (716771299415/2^60)
    (1643) 32768 65226 (1891) 32768 65122 = true := by decide +kernel

theorem nL4Good : NodeOK nL4 := by
  apply NodeOK.stripped (ss := [nL4r0, nL4r1, nL4r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL4r0ok, by decide +kernel, nL4r1ok, by decide +kernel, nL4r2ok, by decide +kernel⟩
theorem nL4step : longStepOK nL4 nL3 (10858/10000) (1032/1000000) (712620781998/2^60)
    (1622) 32768 65330 (1643) 32768 65226 = true := by decide +kernel

theorem nL5Good : NodeOK nL5 := by
  apply NodeOK.stripped (ss := [nL5r0, nL5r1, nL5r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL5r0ok, by decide +kernel, nL5r1ok, by decide +kernel, nL5r2ok, by decide +kernel⟩
theorem nL5step : longStepOK nL5 nL4 (10858/10000) (1018/1000000) (693251700721/2^60)
    (2747) 32768 65433 (1622) 32768 65330 = true := by decide +kernel

theorem planeLExclude {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U)
    {n : V} (hn : ‖n‖ = 1) {H : ℝ} (top : ∀ i, ⟪n,Y i⟫ ≤ H)
    (a : Fin 2 → Label) (inj : Function.Injective a) (onA : ∀ j, ⟪n,Y (a j)⟫ = H)
    (side : ∀ j, 10858/10000 ≤ ‖Y (a j) - Y (a (j+1))‖)
    (lo : ((993215 : ℝ) / 1186657) ≤ H) (hi : H ≤ ((44161 : ℝ) / 52585)) : False := by
  have sp := separation30 hy hu
  have sep : ∀ i j, i ≠ j → 530/1000 ≤ ‖Y i - Y j‖ := by
    intro i j ij
    have := sp i j ij
    rw [chord] at this
    linarith
  have side' : ∀ j, ((10858/10000 : ℚ) : ℝ) ≤ ‖Y (a j) - Y (a (j+1))‖ := by
    push_cast; exact side
  rcases le_total H ((1143511 : ℝ) / 1365289) with hi1 | lo1
  · refine longStep hy hu sep hn a inj top onA side' nL1Good nL0Good planeLGood (planeLMinorant hy.1 sp)
      nL1side nL0side nL1step lo hi1

  rcases le_total H ((73320 : ℝ) / 87481) with hi2 | lo2
  · refine longStep hy hu sep hn a inj top onA side' nL2Good nL1Good planeLGood (planeLMinorant hy.1 sp)
      nL2side nL1side nL2step lo1 hi2

  rcases le_total H ((123543 : ℝ) / 147305) with hi3 | lo3
  · refine longStep hy hu sep hn a inj top onA side' nL3Good nL2Good planeLGood (planeLMinorant hy.1 sp)
      nL3side nL2side nL3step lo2 hi3

  rcases le_total H ((231815 : ℝ) / 276217) with hi4 | lo4
  · refine longStep hy hu sep hn a inj top onA side' nL4Good nL3Good planeLGood (planeLMinorant hy.1 sp)
      nL4side nL3side nL4step lo3 hi4

  refine longStep hy hu sep hn a inj top onA side' nL5Good nL4Good planeLGood (planeLMinorant hy.1 sp)
    nL5side nL4side nL5step lo4 hi

end T30.Two
