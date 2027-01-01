module
public import T30.Side30
public import T30.Longest30
public import T30.Exposure30

@[expose] public section
namespace T30
open Two

theorem bounds_of_ceiling {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U) : Bounds30 Y :=
  ⟨separation30 hy hu, support30 hy hu, exposure30 hy hu, longest30 hy hu, side16_30 hy hu⟩

theorem p3 (Y : Config) (hy : minimizes Y) (_ : stationary Y) (h : energy Y < 359.603945904) : Bounds30 Y :=
  bounds_of_ceiling hy (by unfold Two.U; linarith)
end T30

-- The local theorem audit includes private lemmas.
