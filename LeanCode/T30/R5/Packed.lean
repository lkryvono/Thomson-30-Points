module
public import T30.Net.Join
public import T30.Ball.Guard
public import T30.NetGrams

@[expose] public section

/-!
# The net of balls in the checks of the boxes

A box may use the following fact: a stationary configuration that is not the reference configuration has
Gram distance more than `T` from every relabelled copy of a few centres. `HasNet` is this fact in the form
in which the certificates of the net prove it, `bound` is the test in the box, and `exterior` the conclusion.
The entries of the Gram matrices are stored in units of `10⁻¹¹`, in the packed upper triangle of a box.
-/
namespace T30.Ball.Cert.Packed
noncomputable section
open scoped RealInnerProductSpace
open T30.Ball.NetGrams
set_option maxHeartbeats 1500000

def pid (i j : Nat) := bif Nat.ble i j then Nat.add (Nat.div (Nat.mul j (Nat.add j 1)) 2) i
    else Nat.add (Nat.div (Nat.mul i (Nat.add i 1)) 2) j
def at40 (z k : Nat) := Nat.land (Nat.shiftRight z (Nat.mul 40 k)) (Nat.pred (Nat.shiftLeft 1 40))
def windows (w : Nat) : Windows :=
  ⟨fun i j => at40 w (2*pid i j), fun i j => at40 w (2*pid i j+1)⟩
def entry (c : Nat) (i j : I) := (at40 c (pid i j) : ℤ) - 100000000000

def bound (k : Fin 4) (l : Labels) (_w c t : Nat) : Bool :=
  l.valid && Nat.ble t radius &&
  (List.finRange 30).all fun i => (List.finRange 30).all fun j =>
    (!(i < j)) || (at40 c (pid i j) == at40 (grams k) (pid (l.p i) (l.p j)))

def dist (c : Nat) (Y : Config 30) : ℝ :=
  pairSum fun i j => (⟪Y i, Y j⟫ - (entry c i j : ℝ)/10^11)^2

/-- The nine centres of the net, `C 0 = X` up to an orthogonal map; the Gram matrices of the four centres `used k` that the boxes use. -/
def HasNet (d : Thomson30.Parameters) : Prop :=
  ∃ (Z : Config 30) (C : Fin 9 → Config 30) (sep T R2 α : ℝ), sep ≤ 0.53 ∧ Net.Tube Z C sep T R2 α ∧
    (radius : ℝ) + 64000 ≤ 10^11 * T ∧ T ≤ 4 ∧ energy Z = Thomson30.E (Thomson30.X d) ∧
    (∃ U : V ≃ₗᵢ[ℝ] V, ∀ i, Z i = U (Thomson30.X d i)) ∧
    ∀ k i j, i ≠ j → |10^11 * ⟪C (used k) i, C (used k) j⟫ - (entry (grams k) i j : ℝ)| ≤ 64

theorem exterior {k : Fin 4} {l : Labels} {w c t : Nat}
    {d : Thomson30.Parameters} (net : HasNet d) (ok : bound k l w c t = true)
    {Y : Config 30} (hy : Thomson30.IsConfiguration Y) (sy : Thomson30.Stationary Y)
    (le : Thomson30.E Y ≤ Thomson30.E (Thomson30.X d)) (far : ∀ i j, i < j → 0.53 ≤ ‖Y i - Y j‖)
    (neq : ¬ Thomson30.Congruent Y (Thomson30.X d)) : t/(10:ℝ)^11 < dist c Y := by
  obtain ⟨Z,C,sep,T,R2,α,les,tube,big,small,e,⟨U,hU⟩,close⟩ := net
  obtain ⟨⟨v,tr⟩,eqs⟩ : (l.valid = true ∧ t ≤ radius) ∧ _ := by
    simpa only [bound,Bool.and_eq_true,Nat.ble_eq] using ok
  have no : ¬ Net.Congruent Y Z := by
    rintro ⟨W,σ,h⟩
    exact neq ⟨U.trans W,σ,fun i => by rw [h i,hU]; rfl⟩
  have low : energy Y ≤ energy Z := by rw [public_energy,e]; exact le
  have key := Net.box_near tube ⟨hy.2,hy.1⟩ sy low (fun i j ij => les.trans (far i j ij)) no (used k) (l.perm v) (fun i j => entry c i j) t
    (fun i j ij => by
      have q := List.all_eq_true.mp (List.all_eq_true.mp eqs i (List.mem_finRange i)) j (List.mem_finRange j)
      simp only [ij,decide_true,Bool.not_true,Bool.false_or,beq_iff_eq] at q
      have r : entry c i j = entry (grams k) (l.p i) (l.p j) := by unfold entry; rw [q]
      rw [r]
      exact close k _ _ ((l.perm v).injective.ne ij.ne))
    small (by decide) (by
      have : (t : ℝ) ≤ radius := by exact_mod_cast tr
      linarith)
  exact key
end
end T30.Ball.Cert.Packed
