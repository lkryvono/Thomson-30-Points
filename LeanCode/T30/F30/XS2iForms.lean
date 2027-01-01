module
public import T30.N30.XS2iAll
public import T30.F30.XS2iCells

@[expose] public section

namespace F30.XS2i
open Net N30.XS2i
/-- all kernel checks of the piece of the centre XS2, |d|^2 from 0.0 to 0.0680 -/
theorem forms : Z.Forms W N30.xc 9 := ⟨size, mix, one, lin, fin, psd, allB_iff chord, cls, shape, wsize, allB_iff planes_ok, combs_ok, allB_iff dirs, allB_iff shells_ok, chain, .inr ⟨rfl, allB_iff cube, allB_iff bend, gap⟩⟩
end F30.XS2i
