module
public import T30.Ball.Sound
public import T30.OrbitValues

@[expose] public section

/-! Windows for the lengths of all pairs, and relabellings given with their inverse. -/
namespace T30.Ball
set_option Elab.async false
abbrev I := Fin 30
structure Windows where
  lo : I → I → ℕ
  hi : I → I → ℕ
structure Labels where
  p : I → I
  inv : I → I

def Labels.valid (l : Labels) : Bool :=
  (List.finRange 30).all fun i => l.p (l.inv i) == i && l.inv (l.p i) == i
def Labels.perm (l : Labels) (ok : l.valid = true) : Equiv.Perm I where
  toFun := l.p
  invFun := l.inv
  left_inv := by
    simp [Labels.valid,List.all_eq_true] at ok
    exact fun i => (ok i).2
  right_inv := by
    simp [Labels.valid,List.all_eq_true] at ok
    exact fun i => (ok i).1

noncomputable section
def Contains (A : Windows) (Y : Config 30) : Prop :=
  ∀ i j, i ≠ j → (A.lo i j : ℝ) / 10^11 ≤ chord Y i j ∧ chord Y i j ≤ (A.hi i j : ℝ) / 10^11

theorem public_energy (Y : Config 30) : energy Y = Thomson30.E Y := by
  simp only [energy,pairSum,Thomson30.E,Finset.sum_filter,one_div]
end
end T30.Ball
