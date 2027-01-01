module
public import T30.B4

/-!
# The second derivatives of one edge between two neighbouring knots, tested with few operations

Between two knots the multipliers of an edge are linear in the length `s` of the edge. The products
`m x δ`, `m y ρ` and `m z ρ δ` with `ρ = 1/s` and `δ = 1/√(4 - s²)` then have second derivatives of the
form `J α + H β + K γ`. Here `J`, `H`, `K` are integers made of the values at the two knots, and `α`, `β`,
`γ` lie between bounds that depend on the interval only. The functions pass closed terms on without
evaluating them first; the kernel evaluates each of them once.
-/

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
namespace Cert.Swift
local infixl:65 " +! " => Nat.add
local infixl:65 " -! " => Nat.sub
local infixl:70 " *! " => Nat.mul
local infixl:70 " /! " => Nat.div
local infixl:60 " ≤! " => Nat.ble
local infixl:60 " =! " => Nat.beq

/-- `2^40`, the offset of the stored targets. -/
noncomputable def off40 : Nat := 1099511627776
/-- Bounds of `ρ, -ρ', ρ'', δ, δ', δ''` on an interval; `g` is its word in the table. -/
noncomputable def pl (g i : Nat) := at56 (Nat.shiftRight g 80) i -! U
noncomputable def mi (g i : Nat) := U -! at56 (Nat.shiftRight g 80) i
/-- Bounds of `ρ δ`, `-(ρ δ)'`, `(ρ δ)''`. -/
noncomputable def s0l (g : Nat) := pl g 0 *! pl g 6
noncomputable def s0h (g : Nat) := pl g 1 *! pl g 7
noncomputable def s1l (g : Nat) := mi g 3 *! pl g 6 -! pl g 1 *! pl g 9
noncomputable def s1h (g : Nat) := mi g 2 *! pl g 7 -! pl g 0 *! pl g 8
noncomputable def s2l (g : Nat) := pl g 4 *! pl g 6 +! pl g 0 *! pl g 10 -! 2 *! (mi g 2 *! pl g 9)
noncomputable def s2h (g : Nat) := pl g 5 *! pl g 7 +! pl g 1 *! pl g 11 -! 2 *! (mi g 3 *! pl g 8)
/-- Bounds of `α`, `β`, `γ` for a function with bounds `a0 .. b2` on an interval of `D` units. -/
noncomputable def aL (D a0 b1 : Nat) := 8 *! unit *! (unit *! a0 -! D *! b1)
noncomputable def aH (D b0 b1 b2 : Nat) := 8 *! unit *! (unit *! b0 +! D *! b1) +! D *! D *! b2
noncomputable def bL (D a1 b2 : Nat) := D *! (8 *! unit *! a1 -! 2 *! (D *! b2))
noncomputable def bH (D b1 b2 : Nat) := D *! (8 *! unit *! b1 +! 2 *! (D *! b2))
noncomputable def cc (D b2 : Nat) := D *! D *! b2
noncomputable def fine (D a0 b1 a1 b2 : Nat) := (D *! b1 ≤! unit *! a0) && (2 *! (D *! b2) ≤! 8 *! unit *! a1)

/-- The tests on `x`, `y`, `z`. -/
noncomputable def last (xl xh xl' xh' xc xd yl yh yl' yh' yc yd zl zh zl' zh' zc zd W WU V VU : Nat)
    (r2 r3 r4 s4 xJ xJ' xH xH' xK xK' yJ yJ' yH yH' yK yK' zJ zJ' zH zH' zK zK' : Nat) : Bool :=
  (fun u v p q p' q' => (u +! p ≤! W *! r2 +! (v +! q)) && (u +! p' ≤! W *! r3 +! (v +! q')))
    (xh *! xJ +! xh' *! xH +! xd *! xK) (xl *! xJ' +! xl' *! xH' +! xc *! xK')
    (yh *! yJ' +! yh' *! yH +! yd *! yK' +! WU) (yl *! yJ +! yl' *! yH' +! yc *! yK)
    (yh *! yJ +! yh' *! yH' +! yd *! yK +! WU) (yl *! yJ' +! yl' *! yH +! yc *! yK') &&
  (2 *! (zh *! zJ +! zh' *! zH' +! zd *! zK) +! VU ≤! V *! r4 +! 2 *! (zl *! zJ' +! zl' *! zH +! zc *! zK')) &&
  (2 *! (zh *! zJ' +! zh' *! zH +! zd *! zK') +! VU ≤! V *! s4 +! 2 *! (zl *! zJ +! zl' *! zH' +! zc *! zK))

/-- The coefficients `J`, `H`, `K`, each as a positive and a negative part. -/
noncomputable def mid (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (o0 o1 o xa xb xc ya yb yc za zb zc : Nat) : Bool :=
  f (xa +! xb -! xc) (xc -! (xa +! xb)) (xb +! o0 -! (xa +! o1)) (xa +! o1 -! (xb +! o0)) (xa +! xb +! xc -! o) (o -! (xa +! xb +! xc))
    (ya +! yb -! yc) (yc -! (ya +! yb)) (yb +! o0 -! (ya +! o1)) (ya +! o1 -! (yb +! o0)) (ya +! yb +! yc -! o) (o -! (ya +! yb +! yc))
    (za +! zb -! zc) (zc -! (za +! zb)) (zb +! o0 -! (za +! o1)) (za +! o1 -! (zb +! o0)) (za +! zb +! zc -! o) (o -! (za +! zb +! zc))

/-- Second derivative of the half square at both knots. -/
noncomputable def capE (E v m0 m1 a b c p q : Nat) : Bool :=
  (fun s h0 h1 h2 g0 g1 =>
    (E *! U +! 2 *! (m1 *! h0 +! m0 *! h1) ≤! v *! E +! 2 *! (m1 *! h1 +! m0 *! h0) +! m0 *! s) &&
    (E *! U +! 2 *! (m1 *! g0 +! m0 *! g1) ≤! v *! E +! 2 *! (m1 *! g1 +! m0 *! g0) +! m1 *! s))
    (a +! b -! 2 *! c) (a +! q) (c +! p) 0 (c +! q) (b +! p)
noncomputable def cap (E v m0 m1 x0 x1 y0 y1 z0 z1 : Nat) : Bool :=
  capE E v m0 m1 (x0 *! x0 +! y0 *! y0 +! z0 *! z0) (x1 *! x1 +! y1 *! y1 +! z1 *! z1)
    (x0 *! x1 +! y0 *! y1 +! z0 *! z1) (off40 *! (x0 +! y0 +! z0)) (off40 *! (x1 +! y1 +! z1))
/-- The weight: `w + 2 s w'` at both knots. -/
noncomputable def pull (p q D : Nat) (r0 v w : Nat) : Bool :=
  (D *! (U +! v) +! 2 *! p *! w ≤! D *! r0 +! 2 *! p *! v) && (D *! (U +! w) +! 2 *! q *! w ≤! D *! r0 +! 2 *! q *! v)

/-- Lanes of a word, one after the other. -/
noncomputable def ones64 : Nat := nat_lit 18446744073709551615
noncomputable def l0 (r : Nat) := Nat.land r ones64
noncomputable def l1 (r : Nat) := Nat.land (Nat.shiftRight r 64) ones64
noncomputable def l2 (r : Nat) := Nat.land (Nat.shiftRight r 128) ones64
noncomputable def l3 (r : Nat) := Nat.land (Nat.shiftRight r 192) ones64
noncomputable def l4 (r : Nat) := Nat.land (Nat.shiftRight r 256) ones64
noncomputable def l5 (r : Nat) := Nat.land (Nat.shiftRight r 320) ones64
noncomputable def ones40 : Nat := nat_lit 1099511627775
noncomputable def ones48 : Nat := nat_lit 281474976710655
noncomputable def ones80 : Nat := nat_lit 1208925819614629174706175
noncomputable def ones96 : Nat := nat_lit 79228162514264337593543950335
/-- Two neighbouring values. -/
noncomputable def two40 (v i : Nat) := Nat.land (Nat.shiftRight v (40 *! i)) ones80
noncomputable def two48 (v i : Nat) := Nat.land (Nat.shiftRight v (48 *! i)) ones96
noncomputable def a40 (x : Nat) := Nat.land x ones40
noncomputable def b40 (x : Nat) := Nat.shiftRight x 40
noncomputable def a48 (x : Nat) := Nat.land x ones48
noncomputable def b48 (x : Nat) := Nat.shiftRight x 48
noncomputable def bare (r s : Nat) : Bool :=
  (U ≤! l1 r) && (U ≤! l2 r) && (U ≤! l3 r) && (U ≤! l4 r) && (U ≤! l4 s)

/-- The two directions of an edge have the same bounds up to an exchange of the lanes 2 and 3; up to 32 intervals at once. -/
noncomputable def reps : Nat := Nat.pred (Nat.shiftLeft 1 24576) /! Nat.pred (Nat.shiftLeft 1 768)
noncomputable def mask015 : Nat := reps *! (Nat.pred (Nat.shiftLeft 1 128) +! Nat.shiftLeft (Nat.pred (Nat.shiftLeft 1 64)) 320)
noncomputable def mask2 : Nat := reps *! Nat.shiftLeft (Nat.pred (Nat.shiftLeft 1 64)) 128
noncomputable def mask3 : Nat := reps *! Nat.shiftLeft (Nat.pred (Nat.shiftLeft 1 64)) 192
noncomputable def turned (r s : Nat) : Bool :=
  (Nat.land r mask015 =! Nat.land s mask015) &&
  (Nat.land r mask3 =! Nat.shiftLeft (Nat.land s mask2) 64) && (Nat.shiftLeft (Nat.land r mask2) 64 =! Nat.land s mask3)

noncomputable def coupled (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (E r s m0 m1 x0 x1 y0 y1 z0 z1 : Nat) : Bool :=
  cap E (l1 r) m0 m1 x0 x1 y0 y1 z0 z1 &&
  mid (f (l2 r) (l3 r) (l4 r) (l4 s)) (off40 *! m0) (off40 *! m1) (2 *! off40 *! (m0 +! m1))
    (m0 *! x0) (m1 *! x1) (m0 *! x1 +! m1 *! x0) (m0 *! y0) (m1 *! y1) (m0 *! y1 +! m1 *! y0) (m0 *! z0) (m1 *! z1) (m0 *! z1 +! m1 *! z0)
/-- The third power of `1/s` with the harmonic part; `G` is the polynomial of the interval, `h` its shifted constant. -/
noncomputable def direct (G h c r5 : Nat) : Bool :=
  h +! Nat.land (Nat.shiftRight (c *! G +! (Nat.shiftLeft 1 2391 +! Nat.shiftLeft 1 2495)) 2392) (nat_lit 20282409603651670423947251286015) ≤! unit *! r5 +! L

/-- One edge between the knots `l` and `l + 1`; `i` and `a` are the places of its values at the first one,
`r`, `s` the stored bounds for its two directions. `f` is `last` with the bounds of this interval. -/
noncomputable def cell (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (p q D E G h : Nat) (d : Data) (e c w m x y z r s : Nat) : Bool :=
  direct G h c (l5 r) && pull p q D (l0 r) (a40 w) (b40 w) &&
  bif linked d e then coupled f E r s (a40 m) (b40 m) (a48 x) (b48 x) (a48 y) (b48 y) (a48 z) (b48 z)
  else bare r s
noncomputable def strip (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (p q D E G h : Nat) (d : Data) (rows : Nat → Nat) (l : Nat) : Bool :=
  every (fun e => cell f p q D E G h d e (coeff d (2 *! e)) (two40 d.w (d.k *! e +! l)) (two40 d.m (d.k *! e +! l))
    (two48 d.sb (3 *! (d.k *! e) +! l)) (two48 d.sb (d.k +! (3 *! (d.k *! e) +! l))) (two48 d.sb (2 *! d.k +! (3 *! (d.k *! e) +! l)))
    (atN (rows (2 *! e)) 768 l) (atN (rows (2 *! e +! 1)) 768 l)) 84
noncomputable def signs (g : Nat) : Bool :=
  (U ≤! at56 (Nat.shiftRight g 80) 0) && (at56 (Nat.shiftRight g 80) 3 ≤! U) && (U ≤! at56 (Nat.shiftRight g 80) 4) &&
  (U ≤! at56 (Nat.shiftRight g 80) 6) && (U ≤! at56 (Nat.shiftRight g 80) 8) && (U ≤! at56 (Nat.shiftRight g 80) 10)
/-- The bounds of one interval. -/
noncomputable def panel (D g : Nat) : Bool :=
  fine D (pl g 6) (pl g 9) (pl g 8) (pl g 11) && fine D (pl g 0) (mi g 2) (mi g 3) (pl g 5) &&
  fine D (s0l g) (s1h g) (s1l g) (s2h g) && (pl g 1 *! pl g 9 ≤! mi g 3 *! pl g 6) &&
  (2 *! (mi g 2 *! pl g 9) ≤! pl g 4 *! pl g 6 +! pl g 0 *! pl g 10)
/-- `2 unit² D²`. -/
noncomputable def wide (D : Nat) : Nat := 2 *! (unit *! unit) *! (D *! D)
noncomputable def base (g : Nat) : Nat := unit *! (U +! at40 g 1)
noncomputable def setup (d : Data) (rows : Nat → Nat) (l p q D W g : Nat) : Bool :=
  Nat.blt p q && (at40 g 0 =! p) && signs g && panel D g &&
  bindN (aL D (pl g 6) (pl g 9)) fun xl => bindN (aH D (pl g 7) (pl g 9) (pl g 11)) fun xh => bindN (bL D (pl g 8) (pl g 11)) fun xl' =>
  bindN (bH D (pl g 9) (pl g 11)) fun xh' => bindN (cc D (pl g 10)) fun xc => bindN (cc D (pl g 11)) fun xd =>
  bindN (aL D (pl g 0) (mi g 2)) fun yl => bindN (aH D (pl g 1) (mi g 2) (pl g 5)) fun yh => bindN (bL D (mi g 3) (pl g 5)) fun yl' =>
  bindN (bH D (mi g 2) (pl g 5)) fun yh' => bindN (cc D (pl g 4)) fun yc => bindN (cc D (pl g 5)) fun yd =>
  bindN (aL D (s0l g) (s1h g)) fun zl => bindN (aH D (s0h g) (s1h g) (s2h g)) fun zh => bindN (bL D (s1l g) (s2h g)) fun zl' =>
  bindN (bH D (s1h g) (s2h g)) fun zh' => bindN (cc D (s2l g)) fun zc => bindN (cc D (s2h g)) fun zd =>
  bindN (W *! U) fun WU => bindN (unit *! W) fun V => bindN (V *! U) fun VU => bindN (D *! D) fun E =>
  bindN (Nat.shiftRight g 752) fun G => bindN (base g) fun h =>
  strip (last xl xh xl' xh' xc xd yl yh yl' yh' yc yd zl zh zl' zh' zc zd W WU V VU) p q D E G h d rows l
/-- The interval between the knots `l` and `l + 1`, for all edges. -/
noncomputable def audit (d : Data) (t : Tables) (rows : Nat → Nat) (l : Nat) : Bool :=
  bindN (at40 d.kn l) fun p => bindN (at40 d.kn (l+1)) fun q => bindN (q -! p) fun D =>
  bindN (t.span l) fun g => setup d rows l p q D (wide D) g
noncomputable def turns (rows : Nat → Nat) (e : Nat) : Bool := turned (rows (2 *! e)) (rows (2 *! e +! 1))
end Cert.Swift
