module
meta import T30Reader
public import T30.Pins
public import T30.Matrix

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace T30.Search.Packed
noncomputable section
def args (w b x l c : Nat) : Hints30 := ⟨w,ones30 w,b,x,l,c⟩
variable (t : Tables30) (s : State30) (w b x l c : Nat) (a : Move30)
theorem rev0 : (pinT t s (args w b x l c) a).q0 = revs w s 0 := by rfl
theorem rev30 : (pinT t s (args w b x l c) a).h0 = revs w s 31 := by rfl
theorem d3 : (pinD t s (args w b x l c) a).q0 = threshold (degree w s) 3 := by rfl
theorem d8 : (pinD t s (args w b x l c) a).q5 = threshold (degree w s) 8 := by rfl
theorem t30zero (ok : (branch30 t s (args w b x l c) a).bad = 0) : revs w s 31 = 0 := by
  rw [←rev30 t s w b x l c a]
  rw [smoothEq] at ok
  let L {u v : Nat} (h : Nat.lor u v = 0) := (Nat.or_eq_zero_iff.mp h).1
  let R {u v : Nat} (h : Nat.lor u v = 0) := (Nat.or_eq_zero_iff.mp h).2
  exact R (L (L (L (L (L (L (L (L (L (L (L (ok))))))))))))
end
end T30.Search.Packed
