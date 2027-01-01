module
meta import T30Reader
public import T30.RestoreNat
public import T30.Pins
public import T30.Signals

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
resumeNat "Keys.01.bin" leftEnd30 endRestore
resumeNat "Keys.02.bin" options30 optRestore
