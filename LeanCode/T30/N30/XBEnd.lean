module
public import T30.N30.XBAll

@[expose] public section

namespace N30.XB
open Net
/-- All checks of the ball of the minimizer (no functions of a cell). -/
theorem checks (m : ℕ) : Z.Checks xc m := ⟨size, mix, one, lin, fin, fun _ h => absurd h (Nat.not_lt_zero _), psd, allB_iff chord, cls,
  fun _ h => absurd h (Nat.not_lt_zero _), Or.inl ⟨rfl, rfl⟩⟩
end N30.XB
