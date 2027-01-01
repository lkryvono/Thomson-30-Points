module
meta import T30Reader
public import T30.Twin.VBill

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T30.Twin.Search.Packed.Star
noncomputable section

theorem linked (t : Tables30) (s : State30) (x : Star30) (p : Move30) :
    tw_smoothBill t s x p = tw_variableBill t s x p (nat_lit 4294967295) := by kernel_rfl

theorem billRel (t : Tables30) (b : Size30) (d : Data30) (s : State30) :
    (computeBill t b d s).bad = (input t b d s).err ∧
    (computeBill t b d s).key = (input t b d s).key := by
  unfold computeBill
  rw [tw_smoothPrice,linked]
  let x := billInputs b d
  let a := input t b d s
  exact ⟨(errorNet t (spreadStars s b) b.terms x.todo x.first x.second x.fee _ _).trans (viaErr a),
    (keyNet t (spreadStars s b) b.terms x.todo x.first x.second x.fee _ _).trans (viaKey a)⟩
end
end T30.Twin.Search.Packed.Star
