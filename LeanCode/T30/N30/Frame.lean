module
public import T30.Net.Pull
public import T30.N30.Points
@[expose] public section
/-! The nine centres of the net for 30 points: lengths and frames. -/
namespace N30
open Net
set_option maxRecDepth 100000
theorem frames : Frames 30 8 xc 10436000 where
  unit b h1 h2 := by
    have : allB (fun k => unitOk (xc (Nat.add 1 k)) 30) 8 = true := by decide +kernel
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact allB_iff this k (by omega)
  frame := by
    have : allB (fun b => frameOk (xc b) 30 10436000) 9 = true := by decide +kernel
    exact allB_iff this
/-- The least eigenvalues of the frames are at least `10442500 / 2²⁰ = 9.9587`. -/
theorem dets : ∀ b < 8 + 1, frameDet (xc b) 30 10442500 = true := by
  have : allB (fun b => frameDet (xc b) 30 10442500) 9 = true := by decide +kernel
  exact allB_iff this
end N30
