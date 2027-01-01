module
meta import T30Reader
public import T30.Twin.Sums
public import T30.Twin.Stubs

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace T30.Twin.Search.Packed
noncomputable section
variable (t : Tables30) (s : State30) (w b x l c : Nat) (p : Move30) (A B C H : Nat)
theorem stepwh : tw_partwh t s (args w b x l c) p A B C H = (Edit.mk s w A B C H).wh := by
  simp only [Edit.lt,Edit.back,Edit.out,Edit.wh,Edit.other,sel,agg4,agg31,agg32]
  kernel_rfl
theorem stepother : tw_partother t s (args w b x l c) p A B C H = (Edit.mk s w A B C H).other := by
  simp only [Edit.lt,Edit.back,Edit.out,Edit.wh,Edit.other,sel,agg4,agg31,agg32]
  kernel_rfl
theorem stepqa : tw_partqa t s (args w b x l c) p A B C H = sel w 31 A (rows s) := by
  rewrite [sel,agg31]
  kernel_rfl
theorem stepta : tw_partta t s (args w b x l c) p A B C H = sel w 32 A (revs w s) := by
  rewrite [sel,agg32]
  kernel_rfl
