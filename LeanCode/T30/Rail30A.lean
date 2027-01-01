module
public import T30.FoldBridge
@[expose] public section
set_option autoImplicit false
open T30 T30.Axes T30.Lanes G16.ProdA
namespace X3.RailA
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open Segment30AJ0
def item (i : ℕ) := Axes.Segment.ok src whole.f whole.g.translate whole.W (whole.pool i).translate
theorem head : Trial.All item 0 12 := by
  apply ofAll
  intro i hi
  exact List.all_eq_true.mp accepted i (List.mem_range.mpr hi)
theorem certify (h : Trial.All item 0 whole.dim) : whole.Certified src :=
  ⟨by decide +kernel,h,by decide +kernel,by decide +kernel⟩
end
end X3.RailA
