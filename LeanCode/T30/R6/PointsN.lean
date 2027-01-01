module
public import T30.R6.PointsN0
public import T30.R6.PointsN1
public import T30.R6.PointsN2

@[expose] public section
namespace T30.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pointOK : Walk (tray.point plan) 0 2641 :=
  pointChunk0 |>.join pointChunk1 |>.join pointChunk2
end T30.Wide.N
