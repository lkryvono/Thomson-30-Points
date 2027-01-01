module
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Thomson30
open scoped RealInnerProductSpace

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Configuration := Fin 30 → Point

def IsConfiguration (Y : Configuration) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- Each unordered pair occurs once. Only distinct points are admissible. -/
def E (Y : Configuration) : ℝ :=
  ∑ i : Fin 30, ∑ j : Fin 30 with i < j, 1 / ‖Y i - Y j‖

/-- Orthogonal maps include reflections. -/
def Congruent (Y Z : Configuration) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 30)),
    ∀ i, Y i = U (Z (σ i))

def IsUniqueMinimizer (Z : Configuration) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-- Vanishing tangential force at each point. The diagonal summand is zero. -/
def Stationary (Y : Configuration) : Prop :=
  ∀ i, ∑ j, (‖Y i - Y j‖⁻¹)^3 • (Y j - ⟪Y i, Y j⟫ • Y i) = (0 : Point)

abbrev Parameters := Fin 14 → ℝ

/-- Signed coordinates before normalization. -/
def family (t : Parameters) : Fin 30 → Fin 3 → ℝ :=
  ![![t 0, 1, t 1],
    ![1, t 2, t 3],
    ![1, t 4, t 5],
    ![t 6, t 7, 1],
    ![t 8, 1, t 9],
    ![t 8, -1, -t 9],
    ![-1, -t 4, t 5],
    ![-1, t 2, -t 3],
    ![-1, t 10, t 11],
    ![-t 8, -1, t 9],
    ![-t 8, 1, -t 9],
    ![-1, 0, 0],
    ![1, -t 10, t 11],
    ![t 0, -1, -t 1],
    ![-1, -t 10, -t 11],
    ![1, -t 2, -t 3],
    ![1, 0, 0],
    ![-t 0, 1, -t 1],
    ![1, -t 4, -t 5],
    ![-t 6, -t 7, 1],
    ![t 12, t 13, 1],
    ![1, t 10, -t 11],
    ![-1, -t 2, t 3],
    ![-t 12, t 13, -1],
    ![-t 12, -t 13, 1],
    ![-t 0, -1, t 1],
    ![-t 6, t 7, -1],
    ![t 12, -t 13, -1],
    ![t 6, -t 7, -1],
    ![-1, t 4, -t 5]]

def raw (t : Parameters) (i : Fin 30) : Point := WithLp.toLp 2 (family t i)
def X (t : Parameters) (i : Fin 30) : Point := ‖raw t i‖⁻¹ • raw t i

def lower : Fin 14 → ℤ := ![-32711113, 12675351, -82501221, -49963000, 3629682, 83475274, 44005831, -60347391, 19614149, 69895107, 71186518, 38703435, 26198867, 25157568]
def InBox (t : Parameters) : Prop :=
  ∀ a, (lower a : ℝ) / 100000000 ≤ t a ∧ t a ≤ ((lower a : ℝ) + 1) / 100000000
def IsReference (t : Parameters) : Prop :=
  InBox t ∧ IsConfiguration (X t) ∧ Stationary (X t)

def label : Fin 4 → Fin 30 → Fin 30 := ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], ![13, 15, 18, 28, 5, 4, 29, 22, 14, 10, 9, 11, 21, 0, 8, 1, 16, 25, 2, 26, 27, 12, 7, 24, 23, 17, 19, 20, 3, 6], ![17, 7, 29, 26, 10, 9, 18, 1, 21, 5, 4, 16, 14, 25, 12, 22, 11, 0, 6, 28, 23, 8, 15, 20, 27, 13, 3, 24, 19, 2], ![25, 22, 6, 19, 9, 10, 2, 15, 12, 4, 5, 16, 8, 17, 21, 7, 11, 13, 29, 3, 24, 14, 1, 27, 20, 0, 28, 23, 26, 18]]
def axis : Fin 4 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2]]
def sign : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

def Symmetric (Y : Configuration) : Prop :=
  ∀ g i k, Y (label g i) k = (sign g k : ℝ) * Y i (axis g k)

def EnergyRange (Y : Configuration) : Prop :=
  3596039459037634589794310 / 10^22 ≤ E Y ∧ E Y ≤ 3596039459037634589794311 / 10^22

def Statement : Prop :=
  ∃ t, IsReference t ∧ (∀ s, IsReference s → s = t) ∧ Symmetric (X t) ∧
    EnergyRange (X t) ∧ IsUniqueMinimizer (X t)
end Thomson30
