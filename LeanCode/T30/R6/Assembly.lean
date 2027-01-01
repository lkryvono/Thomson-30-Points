module
public import T30.LabelDeletes
public import T30.OrbitValues
public import T30.Reduce30

@[expose] public section

/-! Composition of the search and analytic obligations for Remaining30.classify. -/
namespace T30.Assembly
open CaseGeometry Finset Thomson30
noncomputable section

def deg {Y : Config} (A : Faceted Y) (i : Label) := (A.neighbors i).card
def eight {Y : Config} (A : Faceted Y) := univ.filter (fun i => deg A i = 8)
def P3 := ∀ Y, minimizes Y → stationary Y → energy Y < 359.603945904 → Bounds30 Y
def P11 := ∀ {Y : Config} (A : Faceted Y), minimizes Y → Bounds30 Y → Ready30 A →
  ∀ i, deg A i ≤ 8
def P12 := ∀ {Y : Config} (A : Faceted Y), minimizes Y → Bounds30 Y → Ready30 A →
  (∀ i, deg A i ≤ 8) → (eight A).card ≤ 2

/-- A terminal of the enumeration, transported to the given physical labelling. -/
structure Plan where
  prices : Set (Search.P.PartialKey × Search.P.Entry)
  tables : Set ((ℕ → List ℕ → Prop) × Search.P.Entry × ℕ × ℕ)
  terminals : Set ℕ
  ends : Set ℕ
  labels : Set (Labels.Rates × ℕ)

variable (s : Plan)
def Prices := ∀ x ∈ s.prices, Search.P.PriceOK x.1 x.2
def Tables := ∀ x ∈ s.tables, Search.P.TableOK x.1 x.2.1 x.2.2.1 x.2.2.2
def SearchOK := Prices s → Tables s → ∀ {Y : Config} (A : Faceted Y), minimizes Y →
  Bounds30 Y → Ready30 A → (∀ i, deg A i ≤ 8) → (eight A).card ≤ 2 →
  ∃ (code : ℕ) (σ : Labels.Numbering), code ∈ s.terminals ∧ Labels.Realizes A σ code
def Route := ∀ code ∈ s.terminals, code ∈ s.ends ∨
  ∃ p, (p,code) ∈ s.labels ∧ Labels.Deletes p code
def LabelsOK := ∀ x ∈ s.labels, ∃ p T, Labels.TableOK x.1 p T
def Role {Y : Config} (A : Faceted Y) :=
  ∀ i j, i ≠ j → ¬ A.Edge i j → (¬ ∃ k, A.Edge i k ∧ A.Edge j k) → 1.071 ≤ chord Y i j
def Common := ∀ {Y : Config} (A : Faceted Y), minimizes Y → Bounds30 Y → Ready30 A → Role A

def Classification := ∀ d, IsReference d → ∀ Y, minimizes Y → stationary Y →
  ∀ A : Faceted Y, Ready30 A → T30.Congruent Y (X d)

end
end T30.Assembly
