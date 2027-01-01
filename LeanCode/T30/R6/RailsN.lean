module
public import T30.R6.RailsN0

@[expose] public section
namespace T30.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem lineOK : Walk (tray.line plan) 0 75 :=
  lineChunk0
end T30.Wide.N
