module
import all T30.Certificates.R6.BankN
public import T30.R6.KeysN
public import T30.R6.RailsN
public import T30.R6.PointsN

@[expose] public section
namespace T30.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem passed : tray.Valid plan := ⟨pickupOK,lineOK,pointOK⟩
end T30.Wide.N
