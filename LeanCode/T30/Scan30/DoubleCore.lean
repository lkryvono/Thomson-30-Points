module
meta import T30Reader
public import T30.Scan30.DoublePool

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open T30.Search T30.Twin.Search T30.Twin.Search.Packed T30.Twin.Search.Packed.Wild
namespace T30.Twin.Search.Packed.Pilot.Batch

@[expose] public section
noncomputable section
def profile (a b e : Nat) : Tables30 :=
  let f := 12+b+2*e-2*a
  ⟨a,f,nPoints-(a+b+e+f),b,e⟩
def dataView (a : Advice) : T30.Search.Packed.Wild.Advice :=
  ⟨a.route,a.stages,a.cuts,a.tape,a.lg,⟨a.cost.rates,a.cost.base,a.cost.stride⟩⟩
theorem dispatch (t : Tables30) (which : ¬t.d8≤1)
    (b : Size30) (d : Data30) (a : Advice) (z code : Nat) (l : List Ticket)
    (ready : ReadyHeader d.root) (left : first t b d a z code l=0)
    (right : second t b d a z l=0) :
    Proved t (offer b d a code l) := by
  intro Ω atlas due links
  have main := @T30.Search.Packed.Unified.accepted t Ω b d (dataView a) z code l
  simp only [T30.Search.Packed.Unified.first,T30.Search.Packed.Unified.second,
    T30.Search.Packed.Unified.Contract,T30.Search.Packed.Unified.Root,
    T30.Search.Packed.Unified.Links,if_neg which] at main
  exact main ⟨atlas,due⟩ ready left right links
end
end

end T30.Twin.Search.Packed.Pilot.Batch
