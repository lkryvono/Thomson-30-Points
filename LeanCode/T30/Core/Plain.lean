module
meta import T30Reader
public import T30.Restore

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
restore "Plain.01.bin" branch30 plainEq
restore "Plain.02.bin" bill30 plainBillEq
