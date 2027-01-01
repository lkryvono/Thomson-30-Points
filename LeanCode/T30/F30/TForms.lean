module
public import T30.N30.TAll
public import T30.F30.TCells

@[expose] public section

namespace F30.T
open Net N30.T
/-- all kernel checks of the piece of the centre T, |d|^2 from 0.0 to 0.1517 -/
theorem forms : Z.Forms W N30.xc 9 := ⟨size, mix, one, lin, fin, psd, allB_iff chord, cls, shape, wsize, allB_iff planes_ok, combs_ok, allB_iff dirs, allB_iff shells_ok, chain, .inr ⟨rfl, allB_iff cube, allB_iff bend, gap⟩⟩
end F30.T
