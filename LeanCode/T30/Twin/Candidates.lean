module
meta import T30Reader
public import T30.Twin.Build
public import T30.Twin.Output
public import T30.Twin.Layout

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
namespace T30.Twin.Search.Packed
noncomputable section

theorem optionsRaw (t : Tables30) (s : State30) (w b x l c : Nat) (p : Move30) :
    tw_options30 t s (args w b x l c) p = (form t s (args w b x l c) p).options t := by
  unfold form
  rewrite [tw_optRestore,tw_endRestore]
  rewrite [←simOptions]
  refine Eq.trans ?_ (varOpts t s w b x l c p (tw_endPlain t s (args w b x l c) p) 4294967295)
  kernel_rfl
end
end T30.Twin.Search.Packed
