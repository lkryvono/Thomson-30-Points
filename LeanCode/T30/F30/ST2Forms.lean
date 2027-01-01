module
public import T30.N30.ST2All
public import T30.F30.ST2Cells

@[expose] public section

namespace F30.ST2
open Net N30.ST2
/-- all kernel checks of the piece of the centre ST2, |d|^2 from 0.0845 to 0.1517 -/
theorem forms : Z.Forms W N30.xc 9 := ⟨size, mix, one, lin, fin, psd, allB_iff chord, cls, shape, wsize, allB_iff planes_ok, combs_ok, allB_iff dirs, allB_iff shells_ok, chain, .inr ⟨rfl, allB_iff cube, allB_iff bend, gap⟩⟩
end F30.ST2
