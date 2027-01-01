module
public import T30.QuadPatchCost

@[expose] public section
noncomputable section
namespace T30.Quad
open CaseGeometry Face

theorem sufficient :
    Two.U + (30 * rd qp.q - 2*rd qp.nu) * (2*Real.pi) <
    base + (2*rd kind0.L + 4*rd kind1.L + 46*rd kind2.L + 4*rd kind3.L) := by
  norm_num [rd,qp,scale,base,Colour.floorPay,Colour.charge,Wide.scale,Wide.mix,Wide.plain,Wide.both,Two.sumI,Two.U,kind0,kind1,kind2,kind3]
  linarith [Real.pi_lt_d20]

theorem test2_of (H : Proof) {Y : Config} (E : energy Y ≤ Two.U) {A : Faceted Y} [ShortSides A] (g : Geometry A) :
    A.Test2 := by
  intro i j R f p
  exact sufficient.not_ge ((add_le_add le_rfl (patch_sum R H g p)).trans
    ((bill_upper R p.center_i p.center_j g).trans (add_le_add E le_rfl)))
theorem no_adjacent30 (H : Proof) {Y : Config} (E : energy Y ≤ Two.U) {A : Faceted Y}
    (sh : ∀ i j k, {i,j,k} ∈ A.tiles →
        chord Y i j < 0.868 ∨ chord Y j k < 0.868 ∨ chord Y k i < 0.868)
    (g : Geometry A) {i j : Label} (ed : A.Edge i j) (di : (A.neighbors i).card = 4) :
    (A.neighbors j).card ≠ 4 := by
  letI : ShortSides A := ⟨sh⟩
  exact A.independent_four g.admiss g.cap g.facial (test2_of H E g) ed di
end T30.Quad

-- The local theorem audit includes private lemmas.
