module
public import T30.N30.RX4iAll
public import T30.F30.RX4iCells

@[expose] public section

namespace F30.RX4i
open Net N30.RX4i
/-- all kernel checks of the piece of the centre RX4, |d|^2 from 0.0 to 0.0750 -/
theorem forms : Z.Forms W N30.xc 9 := ⟨size, mix, one, lin, fin, psd, allB_iff chord, cls, shape, wsize, allB_iff planes_ok, combs_ok, allB_iff dirs, allB_iff shells_ok, chain, .inr ⟨rfl, allB_iff cube, allB_iff bend, gap⟩⟩
end F30.RX4i
