module
public import T30.R6.Perm
public import T30.R6.Original
public import T30.RealRoot

@[expose] public section

/-! The tree of boxes of one triangulation, and the statement that its root and its cuts are correct. -/
namespace T30.Assembly
noncomputable section

structure ProofTree where
  e : ℕ
  root : ℕ
  inv : Cert.Net.Inv
  lib : List Cert.Stamp
  branches : List (ℕ × Cert.Cut)
def Graphs (s : Plan) (tree : ℕ → ProofTree) :=
  ∀ c ∈ s.ends,
    let t := tree c
    One.labelsFit c t.e t.root = true ∧ Cert.Net.proveAll t.inv t.e t.root t.lib t.branches = true
end
end T30.Assembly
