module
meta import T30Reader
public import T30.Twin.Inline

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T30.Twin.Search.Packed
noncomputable section
theorem postLink (t : Tables30) (s : State30) (h : Hints30) (p : Move30) :
    tw_smooth30 t s h p = tw_varPost t s h p (tw_endPlain t s h p) (nat_lit 4294967295) := by
  inline_gate
end
end T30.Twin.Search.Packed
