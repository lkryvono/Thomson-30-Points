module
public import T30.N30.XAll
public import T30.F30.XCells

@[expose] public section

namespace F30.X
open Net N30.X
/-- all kernel checks of the piece of the centre X, |d|^2 from 0.0618 to 0.1517 -/
theorem forms : Z.Forms W N30.xc 9 := ⟨size, mix, one, lin, fin, psd, allB_iff chord, cls, shape, wsize, allB_iff planes_ok, combs_ok, allB_iff dirs, allB_iff shells_ok, chain, .inl rfl⟩
end F30.X
