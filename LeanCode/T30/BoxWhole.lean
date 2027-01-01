module
public import T30.AllRoutes8
public import T30.Certificates.BoxInventory.BoxInventory
@[expose] public section
namespace T30.Assembly.Production
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- Every triangulation that the search leaves has its boxes. -/
theorem whole : T30.NetPaid.roster8.map Prod.fst = singleCodes ++ branchCodes :=
  T30.NetPaid.rosterKeys.trans (by decide +kernel)
end T30.Assembly.Production
