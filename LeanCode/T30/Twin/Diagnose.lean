module
meta import T30Reader
public import T30.ExtractBad
public import T30.Twin.Output

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace T30.Twin.Search.Packed
noncomputable section
end
end T30.Twin.Search.Packed
