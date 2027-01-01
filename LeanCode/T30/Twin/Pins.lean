module
meta import T30Reader
public import T30.Restore
public import T30.Extract

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
restore "Pins.02.bin" tw_branch30 tw_smoothEq
abbrev30 "Pins.01.bin"
