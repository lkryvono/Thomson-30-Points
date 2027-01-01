module
public import T30.R6.Assembly

@[expose] public section

/-! `Actual A`: what is known of the hull of a minimizer before the search. -/
namespace T30.Assembly
open CaseGeometry
noncomputable section

structure Actual {Y : Config} (A : Faceted Y) : Prop where
  minimal : minimizes Y
  bounds : Bounds30 Y
  ready : Ready30 A
  max : ∀ i, deg A i ≤ 8
  eight : (Assembly.eight A).card ≤ 2

end
end T30.Assembly
