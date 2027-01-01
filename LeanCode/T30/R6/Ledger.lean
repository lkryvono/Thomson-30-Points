module
public import T30.R6.Reduce
public import T30.R6.Classes
public import T30.R6.Actual
public import T30.GeoRoot

@[expose] public section

/-! Composition using local price evidence. The class number is determined by the
actual hull, so the four lane bounds need only hold for its own class. -/
namespace T30.Assembly
open CaseGeometry Search.Surface
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {Y : Config} (A : Faceted Y) (s : Plan)

def HasRoot :=
  let t := classOf A.atlas
  let n := center t
  ∃ seed w, deg A seed=n ∧ w∈rootList t n ∧ Present A.atlas seed t (fanHeader n w)

/-- The numbers of vertices of each degree are those of one of the classes of the search. -/
def Counts := ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A ∈ Census.live
variable (profile : ℕ → Plan)
def ClassTables :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A ∈ Census.live →
    Tables (profile (Census.index A))
def Branches :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A ∈ Census.live →
    Prices (profile (Census.index A)) → Tables (profile (Census.index A)) → HasRoot A →
    ∃ (code : ℕ) (σ : Labels.Numbering), code ∈ s.terminals ∧ Labels.Realizes A σ code

end
end T30.Assembly
