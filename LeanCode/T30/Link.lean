module
meta import T30Reader
public import T30.Inline

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T30.Search.Packed
noncomputable section
theorem postLink (t : Tables30) (s : State30) (h : Hints30) (p : Move30) :
    smooth30 t s h p = varPost t s h p (endPlain t s h p) (nat_lit 4294967295) := by
  inline_gate
end
end T30.Search.Packed
