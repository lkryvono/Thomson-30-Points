module
meta import T30Reader
public import T30.Restore

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
restore "Plain.01.bin" tw_branch30 tw_plainEq
restore "Plain.02.bin" tw_bill30 tw_plainBillEq
