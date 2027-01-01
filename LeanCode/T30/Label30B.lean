module
public import T30.Patches30B
public import T30.Ledger30B
public import T30.PayRows30B
@[expose] public section
open T30 T30.Lanes
namespace X3
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open T30.Labels
theorem labelB  : ∃ q T, TableOK edge1 q T :=
  B.prices ⟨checkedPagesB,RailB.certify (RailB.checkedSegmentsB),B.transferAll⟩
