module
meta import T30Reader
public import T30.Twin.RootWords

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T30.Twin.Search.Packed
noncomputable section

def fanStart (n : Nat) (d : Data30) : Run30 :=
  ⟨fan30 n d.root, root30 0, d.tree, 0⟩
def fanEnd (n : Nat) (t : Tables30) (b : Size30) (d : Data30) :=
  runFrom t (fanStart n d) b.levels
end
end T30.Twin.Search.Packed
