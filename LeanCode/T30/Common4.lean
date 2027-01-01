module
public import T30.RadReal
public import T30.R6.Pair30

@[expose] public section
namespace T30.One
open CaseGeometry
theorem pairTest_of_min {Y : Config} {A : Faceted Y} (hy : minimizes Y) (b : Bounds30 Y) (g : Ready30 A) : PairTest A :=
  T30.common_for_classify A hy b g
end T30.One
