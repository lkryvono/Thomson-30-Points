module
meta import T30Reader
public import T30.Defs

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
circuit30 "Base.bin"
