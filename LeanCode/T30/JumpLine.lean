module
public import T30.JumpBound
public import T30.Trilinear

@[expose] public section

namespace T30.One
theorem along_piecewise {u : ℝ → ℝ} {a t : ℝ} {s : Finset ℝ} {J : ℝ → ℝ}
    (h : Jump.Piecewise u s a J) (ht : inside t) :
    along u t a (∑ b ∈ s, J b*b*(1-b)) := h.bound ht.1 ht.2

theorem along_budget {u : ℝ → ℝ} {a t j : ℝ} {s : Finset ℝ} {J : ℝ → ℝ}
    (h : Jump.Piecewise u s a J) (ht : inside t)
    (budget : (∑ b ∈ s, J b*b*(1-b)) ≤ j) :
    along u t a j := (h.bound ht.1 ht.2).trans (add_le_add le_rfl budget)
end T30.One

-- The local theorem audit includes private lemmas.
