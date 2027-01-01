module
meta import T30Reader
public import T30.Restore
public import T30.Extract

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
restore "Pins.02.bin" branch30 smoothEq
abbrev30 "Pins.01.bin"
