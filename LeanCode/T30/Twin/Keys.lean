module
meta import T30Reader
public import T30.RestoreNat
public import T30.Twin.Pins
public import T30.Twin.Signals

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
resumeNat "Keys.01.bin" tw_leftEnd30 tw_endRestore
resumeNat "Keys.02.bin" tw_options30 tw_optRestore
