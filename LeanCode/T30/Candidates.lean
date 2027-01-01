module
meta import T30Reader
public import T30.Build
public import T30.Output
public import T30.Layout

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
namespace T30.Search.Packed
noncomputable section

theorem optionsRaw (t : Tables30) (s : State30) (w b x l c : Nat) (p : Move30) :
    options30 t s (args w b x l c) p = (form t s (args w b x l c) p).options t := by
  unfold form
  rewrite [optRestore,endRestore]
  rewrite [←simOptions]
  refine Eq.trans ?_ (varOpts t s w b x l c p (endPlain t s (args w b x l c) p) 4294967295)
  kernel_rfl
end
end T30.Search.Packed
