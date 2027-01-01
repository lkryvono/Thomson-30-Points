module
import all T30.Certificates.R6.BankT
public import T30.R6.KeysT
public import T30.R6.RailsT
public import T30.R6.PointsT

@[expose] public section
namespace T30.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem passed : tray.Valid plan := ⟨pickupOK,lineOK,pointOK⟩
end T30.Wide.T
