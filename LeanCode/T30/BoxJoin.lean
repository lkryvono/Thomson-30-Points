module
public import T30.BoxPay

@[expose] public section
namespace T30.Assembly.Production
open CaseGeometry Thomson30
noncomputable section

def Solved (c : ℕ) :=
  ∀ {d : Parameters}, IsReference d → ∀ {Y : Config} (A : Faceted Y), Actual A →
    ∀ {σ}, Labels.Realizes A σ c → T30.Congruent Y (X d)

def Covers (c : ℕ) (t : ProofTree) :=
  One.labelsFit c t.e t.root = true ∧ Cert.Net.proveAll t.inv t.e t.root t.lib t.branches = true

theorem solveTree {c : ℕ} {t : ProofTree} (g : Covers c t)
    (paid : ∀ z ∈ t.lib, Pay8 z) : Solved c := by
  intro d hd Y A a σ real
  obtain ⟨z,hz,ρ,shape,inside⟩ := One.to_stamp a.ready real g.1 g.2
  obtain ⟨B,m⟩ := renumber ρ A a.minimal a.ready
  have move : One.Relabel A ρ B := by
    intro i j k face
    exact (m.tiles _).mpr (by simpa using face)
  apply original hd a.minimal ρ
  exact fun hy => paid z hz hd A B hy m.ready move shape inside

theorem ofParts {s : Plan} {roots trees : List ℕ}
    (inventory : ∀ c ∈ s.ends, c ∈ roots ∨ c ∈ trees)
    (single : ∀ c ∈ roots, Solved c) (branched : ∀ c ∈ trees, Solved c) :
    Settled s := by
  intro d hd Y A a σ c h real
  rcases inventory c h with r | b
  · exact single c r hd A a real
  exact branched c b hd A a real

def Receipt (c : ℕ) := ∃ t : ProofTree, Covers c t ∧ ∀ z ∈ t.lib, Pay8 z

theorem resolve {c : ℕ} (receipt : Receipt c) : Solved c := by
  obtain ⟨t,check,paid⟩ := receipt
  exact solveTree check paid

end
end T30.Assembly.Production
