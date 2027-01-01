module
public import T30.R6.PointsT0
public import T30.R6.PointsT1
public import T30.R6.PointsT2
public import T30.R6.PointsT3
public import T30.R6.PointsT4

@[expose] public section
namespace T30.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pointOK : Walk (tray.point plan) 0 4553 :=
  pointChunk0 |>.join pointChunk1 |>.join pointChunk2 |>.join pointChunk3 |>.join pointChunk4
end T30.Wide.T
