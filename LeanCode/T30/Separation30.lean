module
public import T30.SepStep
public import T30.SepBase
public import T30.Crossing
public import T30.Sep485
public import T30.Sep512
public import T30.Sep525
public import T30.Sep528
public import T30.Sep529
public import T30.Sep530

@[expose] public section

namespace T30.Two
set_option maxHeartbeats 1500000
theorem separation30 {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U) : Separated Y := by
  have g424 : Beyond Y 424 := by
    intro i j ij
    have h : 0.424 < ‖Y i - Y j‖ := lt_of_not_ge fun le => (not_lt.mpr hu) (short_energy hy.1 ij le)
    push_cast; linarith
  have g485 : Beyond Y 485 := by
    refine sepStep hy hu g424 (G := s485grid) s485_res s485_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s485_m0
    · exact s485_m1
    · exact s485_m2
    · exact s485_m3
    · exact s485_m4
  have g512 : Beyond Y 512 := by
    refine sepStep hy hu g485 (G := s512grid) s512_res s512_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s512_m0
    · exact s512_m1
    · exact s512_m2
    · exact s512_m3
    · exact s512_m4
  have g525 : Beyond Y 525 := by
    refine sepStep hy hu g512 (G := s525grid) s525_res s525_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s525_m0
    · exact s525_m1
    · exact s525_m2
    · exact s525_m3
    · exact s525_m4
  have g528 : Beyond Y 528 := by
    refine sepStep hy hu g525 (G := s528grid) s528_res s528_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s528_m0
    · exact s528_m1
    · exact s528_m2
    · exact s528_m3
    · exact s528_m4
  have g529 : Beyond Y 529 := by
    refine sepStep hy hu g528 (G := s529grid) s529_res s529_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s529_m0
    · exact s529_m1
    · exact s529_m2
    · exact s529_m3
    · exact s529_m4
  have g530 : Beyond Y 530 := by
    refine sepStep hy hu g529 (G := s530grid) s530_res s530_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s530_m0
    · exact s530_m1
    · exact s530_m2
    · exact s530_m3
    · exact s530_m4
  intro i j ij
  have h := g530 i j ij
  push_cast at h
  unfold chord
  linarith
end T30.Two

-- The local theorem audit includes private lemmas.
