module
public import T30.Ball.Duel

@[expose] public section

/-! # The net of balls: statement

`n` points on the sphere, a minimizer candidate `X`, and finitely many further configurations `C a` ("centres").
All relabelled copies `C a ∘ σ` are used. `Clear X C sep a lo hi` says: a stationary configuration `Y` with energy at
most that of `X`, all distances at least `sep`, turned so that it is aligned to `C a`, with `C a` a nearest copy and
`lo ≤ |Y - C a|² ≤ hi`, is congruent to `X`. -/
noncomputable section
namespace Net
open Finset T30.Ball
open scoped RealInnerProductSpace
set_option Elab.async false
variable {n : ℕ} {ι : Type}

/-- Equal up to an orthogonal map and a relabelling. -/
def Congruent (Y Z : Config n) : Prop :=
  ∃ (U : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin n)), ∀ i, Y i = U (Z (σ i))

/-- All distances are at least `sep`. -/
def Far (sep : ℝ) (Y : Config n) : Prop := ∀ i j, i < j → sep ≤ chord Y i j

/-- No copy of a centre is nearer to `Y` than `C a`. -/
def Nearest (C : ι → Config n) (a : ι) (Y : Config n) : Prop :=
  ∀ (b : ι) (τ : Equiv.Perm (Fin n)) (Q : V ≃ₗᵢ[ℝ] V), mass (Y - C a) ≤ mass (Y - Q ∘ C b ∘ τ)

/-- The competitors in the tube of a centre. -/
structure Rival (X : Config n) (C : ι → Config n) (sep : ℝ) (a : ι) (Y : Config n) : Prop where
  adm : admissible Y
  stat : stationary Y
  low : energy Y ≤ energy X
  far : Far sep Y
  gauge : Gauge (C a) (Y - C a)
  near : Nearest C a Y

/-- There is no rival with `lo ≤ |Y - C a|² ≤ hi` except the copies of `X`. -/
def Clear (X : Config n) (C : ι → Config n) (sep : ℝ) (a : ι) (lo hi : ℝ) : Prop :=
  ∀ Y, Rival X C sep a Y → lo ≤ mass (Y - C a) → mass (Y - C a) ≤ hi → Congruent Y X

/-- The certificates of a net: for every centre a frame constant and a chain of cleared intervals from `0` to `R2`. -/
structure Tube (X : Config n) (C : ι → Config n) (sep T R2 α : ℝ) : Prop where
  unit : ∀ a i, ‖C a i‖ = 1
  frame : ∀ a, FrameLower (C a) α
  radius : 0 ≤ R2 ∧ R2 < α
  small : 12 * T < α ^ 2
  limit : T ≤ α * R2 - 5 * R2 ^ 2 / 12
  chain : ∀ a (t : ℝ), 0 ≤ t → t ≤ R2 → ∃ lo hi, lo ≤ t ∧ t ≤ hi ∧ Clear X C sep a lo hi

/-- **The net theorem.** A stationary configuration with energy at most that of `X` that is not congruent to `X` has
Gram distance more than `T` from every relabelled copy of every centre. -/
def NetStatement : Prop :=
  ∀ {n : ℕ} {ι : Type} [Finite ι] {X : Config n} {C : ι → Config n} {sep T R2 α : ℝ}, Tube X C sep T R2 α →
    ∀ {Y : Config n}, admissible Y → stationary Y → energy Y ≤ energy X → Far sep Y → ¬ Congruent Y X →
      ∀ (a : ι) (σ : Equiv.Perm (Fin n)), T < gram (C a ∘ σ) Y

/-- The form for the boxes: `z` holds the Gram entries of the copy in units of `10⁻¹¹`, `t` is the radius in the same
units, and `T` exceeds `t` by the price `err` of the rounding. -/
def BoxStatement : Prop :=
  ∀ {n : ℕ} {ι : Type} [Finite ι] {X : Config n} {C : ι → Config n} {sep T R2 α : ℝ}, Tube X C sep T R2 α →
    ∀ {Y : Config n}, admissible Y → stationary Y → energy Y ≤ energy X → Far sep Y → ¬ Congruent Y X →
      ∀ (a : ι) (σ : Equiv.Perm (Fin n)) (z : Fin n → Fin n → ℤ) (t : ℕ),
        (∀ i j, i < j → |10 ^ 11 * ⟪C a (σ i), C a (σ j)⟫ - (z i j : ℝ)| ≤ 1) →
        T ≤ 4 → n ≤ 32 → (t : ℝ) + 1000 ≤ 10 ^ 11 * T →
        (t : ℝ) / 10 ^ 11 < pairSum fun i j => (⟪Y i, Y j⟫ - (z i j : ℝ) / 10 ^ 11) ^ 2

end Net
