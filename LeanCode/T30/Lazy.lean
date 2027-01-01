module
public import T30.Rec10
@[expose] public section
/-! The same functions as in `Node10` and `Walk10`, written so that the kernel evaluates every closed term once
and copies little: all fields of a structure are taken at once, and shared terms are passed on unevaluated.
(The kernel finds a term again by its hash value, and a numeral has the hash value of its last 64 bits; many
different numerals with 64 zero bits at the end would slow it down. Unevaluated terms do not have this problem.) -/
noncomputable section
namespace Node10
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:60 " =' " => Nat.beq
local infixl:63 " &' " => Nat.land
local infixl:63 " |' " => Nat.lor
local infixl:75 " <<' " => Nat.shiftLeft
local infixl:75 " >>' " => Nat.shiftRight

def side1c (on v0 v1 w0 w1 sp sm P Q rp rm wu wr sigP sigM hh row wor e : Nat) (Xn Xp Yn Yp Zn Zp w Sp Sn B B' : Nat) : Bool :=
  geW (Sp +' B) (sp *' kv +' Sn +' B' +' sigP *' on) hh && geW (Sp +' B') (sm *' kv +' Sn +' B +' sigM *' on) hh &&
  geW (Xp +' Yp +' kU *' on) (P *' ku +' Xn +' Yn +' feeU (lane row 3) e *' on) hh && geW (Xp +' Yn +' kU *' on) (Q *' ku +' Xn +' Yp +' feeU (lane row 2) e *' on) hh &&
  geW (Zp +' kZ *' on) (rp *' ku +' Zn +' feeU (lane row 4) e *' on) hh && geW (Zn +' kZ *' on) (rm *' ku +' Zp +' feeU (lane wor 4) e *' on) hh &&
  geW (wu *' kw) (w +' kW *' on) hh && geW (w0 *' v0 +' w1 *' v1 +' kR *' on) (wr *' kw +' feeW (lane row 0) e *' on) hh
def side1b (on a0 a1 b0 b1 b2 c0 c1 c2 c3 q0 q1 Q0 Q1 Q2 r0 r1 R0 R1 R2 s0 s1 S0 S1 S2 hr p1 p2 p3 p4 p5 p6 p7 : Nat)
    (m0 m1 A0 A1 B0 B1 : Nat) (M1 M2 M3 M4 M5 M6 M7 sum : Nat) (row e tl : Nat)
    (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (w : Nat)
    (x00 x01 x11 y00 y01 y11 z00 z01 z11 e00 e01 e11 : Nat) : Bool :=
  f (2 *' bO *' (m0 *' q0 +' m1 *' q1)) (2 *' (x00 *' Q0 +' x01 *' Q1 +' x11 *' Q2))
    (2 *' bO *' (m0 *' r0 +' m1 *' r1)) (2 *' (y00 *' R0 +' y01 *' R1 +' y11 *' R2))
    (4 *' bO *' (m0 *' s0 +' m1 *' s1)) (4 *' (z00 *' S0 +' z01 *' S1 +' z11 *' S2)) w
    (hr *' kr +' (sum *' kM +' kS) *' on +' K1 *' (A0 *' a0 +' A1 *' a1) +' K22 *' w +' 2 *' bO *' ((x00 +' y00 +' z00) *' b0 +' (x01 +' y01 +' z01) *' b1 +' (x11 +' y11 +' z11) *' b2))
    (K22 *' (M1 *' p1 +' M2 *' p2 +' M3 *' p3 +' M4 *' p4 +' M5 *' p5 +' M6 *' p6 +' M7 *' p7 +' tl) +' km *' (m0 *' a0 +' m1 *' a1) +'
      (m0 *' e00 *' c0 +' (m1 *' e00 +' 2 *' m0 *' e01) *' c1 +' (m0 *' e11 +' 2 *' m1 *' e01) *' c2 +' m1 *' e11 *' c3) +' feeS (lane row 1 +' lane row 5 -' jU) e *' on)
    (K22 *' (B0 *' a0 +' B1 *' a1)) (kB *' (a0 +' a1))
def side1a (on a0 a1 b0 b1 b2 c0 c1 c2 c3 q0 q1 Q0 Q1 Q2 r0 r1 R0 R1 R2 s0 s1 S0 S1 S2 hr p1 p2 p3 p4 p5 p6 p7 v0 v1 : Nat)
    (sp sm P Q rp rm wu wr : Nat) (M1 M2 M3 M4 M5 M6 M7 sum sigP sigM : Nat) (tl hh row wor e : Nat)
    (m0 m1 x0 x1 y0 y1 z0 z1 A0 A1 B0 B1 w0 w1 : Nat) : Bool :=
  side1b on a0 a1 b0 b1 b2 c0 c1 c2 c3 q0 q1 Q0 Q1 Q2 r0 r1 R0 R1 R2 s0 s1 S0 S1 S2 hr p1 p2 p3 p4 p5 p6 p7
    m0 m1 A0 A1 B0 B1 M1 M2 M3 M4 M5 M6 M7 sum row e tl (side1c on v0 v1 w0 w1 sp sm P Q rp rm wu wr sigP sigM hh row wor e) (w0 *' a0 +' w1 *' a1)
    (m0 *' x0) (m0 *' x1 +' m1 *' x0) (m1 *' x1) (m0 *' y0) (m0 *' y1 +' m1 *' y0) (m1 *' y1) (m0 *' z0) (m0 *' z1 +' m1 *' z0) (m1 *' z1)
    (x0 *' x0 +' y0 *' y0 +' z0 *' z0) (x0 *' x1 +' y0 *' y1 +' z0 *' z1) (x1 *' x1 +' y1 *' y1 +' z1 *' z1)
/-- `side1` -/
def side1L (u : Uni) (tl hh : Nat) (d : Knot) (p : Pol) (row wor e : Nat) (v : Base) : Bool :=
  Uni.rec (motive := fun _ => Bool) (fun on a0 a1 b0 b1 b2 c0 c1 c2 c3 q0 q1 Q0 Q1 Q2 r0 r1 R0 R1 R2 s0 s1 S0 S1 S2 hr p1 p2 p3 p4 p5 p6 p7 v0 v1 =>
    Base.rec (motive := fun _ => Bool) (fun sp sm P Q rp rm wu wr => Pol.rec (motive := fun _ => Bool) (fun M1 M2 M3 M4 M5 M6 M7 sum sigP sigM =>
      Knot.rec (motive := fun _ => Bool) (side1a on a0 a1 b0 b1 b2 c0 c1 c2 c3 q0 q1 Q0 Q1 Q2 r0 r1 R0 R1 R2 s0 s1 S0 S1 S2 hr p1 p2 p3 p4 p5 p6 p7 v0 v1
        sp sm P Q rp rm wu wr M1 M2 M3 M4 M5 M6 M7 sum sigP sigM tl hh row wor e) d) p) v) u

def side1Ac (on hh row e : Nat) (sp sm wu wr sigP sigM wv w Sp Sn B B' : Nat) : Bool :=
  geW (Sp +' B) (sp *' kv +' Sn +' B' +' sigP *' on) hh && geW (Sp +' B') (sm *' kv +' Sn +' B +' sigM *' on) hh &&
  geW (wu *' kw) (w +' kW *' on) hh && geW (wv +' kR *' on) (wr *' kw +' feeW (lane row 0) e *' on) hh
def side1Ab (on a0 a1 hr p1 p2 p3 p4 p5 p6 p7 v0 v1 : Nat) (sp sm wu wr : Nat) (M1 M2 M3 M4 M5 M6 M7 sum sigP sigM : Nat)
    (tl hh row e : Nat) (B0 B1 w0 w1 w : Nat) : Bool :=
  side1Ac on hh row e sp sm wu wr sigP sigM (w0 *' v0 +' w1 *' v1) w (hr *' kr +' (sum *' kM +' kS) *' on +' K22 *' w)
    (K22 *' (M1 *' p1 +' M2 *' p2 +' M3 *' p3 +' M4 *' p4 +' M5 *' p5 +' M6 *' p6 +' M7 *' p7 +' tl) +' feeS (lane row 1 +' lane row 5 -' jU) e *' on)
    (K22 *' (B0 *' a0 +' B1 *' a1)) (kB *' (a0 +' a1))
/-- `side1A` -/
def side1AL (u : Uni) (tl hh : Nat) (d : Knot) (p : Pol) (row e : Nat) (v : Base) : Bool :=
  Uni.rec (motive := fun _ => Bool) (fun on a0 a1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr p1 p2 p3 p4 p5 p6 p7 v0 v1 =>
    Base.rec (motive := fun _ => Bool) (fun sp sm _ _ _ _ wu wr => Pol.rec (motive := fun _ => Bool) (fun M1 M2 M3 M4 M5 M6 M7 sum sigP sigM =>
      Knot.rec (motive := fun _ => Bool) (fun _ _ _ _ _ _ _ _ _ _ B0 B1 w0 w1 =>
        side1Ab on a0 a1 hr p1 p2 p3 p4 p5 p6 p7 v0 v1 sp sm wu wr M1 M2 M3 M4 M5 M6 M7 sum sigP sigM tl hh row e B0 B1 w0 w1 (w0 *' a0 +' w1 *' a1)) d) p) v) u

/-- `slack` after the fields are taken; x, y, z = the sides -/
def slackB (hm d0 d1 d2 goal t0 t1 t1s t2 c0 c1 c2 q0 p0 q1 p1 q2 p2 A a0 a1 a2 Dl Dh Pb E0 E1 E2 : Nat)
    (xc xU xV xw xr x0 x1 x2 x3 x4 x5 x6 x7 x8 xu xv xz xx : Nat) (yc yU yV yw yr y0 y1 y2 y3 y4 y5 y6 y7 y8 yu yv yz yx : Nat)
    (M0 M1 M2 : Nat) (zc zU zV zw zr z0 z1 z2 z3 z4 z5 z6 z7 z8 zz zx : Nat) : Nat :=
  (h729 +' (lift ((xc +' M0 *' c0) *' o1 +' (yc +' M1 *' c1) *' o9 +' xU *' t1 +' yV *' t0) *' o1 +'
    ((zc +' M2 *' c2) *' o9 +' yU *' t2 +' zV *' t1s) *' o81 +' (((zU *' t0 +' xV *' t2) *' k1) &' m1) *' o9) +'
    (hm *' A +' d0 *' a0 +' d1 *' a1 +' d2 *' a2 +' xr *' p0 +' yr *' p1 +' zr *' p2) +'
    (x0 *' (Dl &' mi0) +' x1 *' (Dl &' mi1) +' x2 *' (Dl &' mi2) +' x3 *' (Dl &' mi3) +' x4 *' (Dl &' mi4) +' x5 *' (Dl &' mi5) +' x6 *' (Dl &' mi6) +' x7 *' (Dl &' mi7) +' x8 *' (Dl &' mi8)) +'
    (y0 *' (Dl &' mj0) +' y1 *' (Dl &' mj1) +' y2 *' (Dl &' mj2) +' y3 *' (Dl &' mj3) +' y4 *' (Dl &' mj4) +' y5 *' (Dl &' mj5) +' y6 *' (Dl &' mj6) +' y7 *' (Dl &' mj7) +' y8 *' (Dl &' mj8)) +'
    (z0 *' (Dl &' mk0) +' z1 *' (Dl &' mk1) +' z2 *' (Dl &' mk2) +' z3 *' (Dl &' mk3) +' z4 *' (Dl &' mk4) +' z5 *' (Dl &' mk5) +' z6 *' (Dl &' mk6) +' z7 *' (Dl &' mk7) +' z8 *' (Dl &' mk8))) -'
  ((xw *' q0 +' yw *' q1 +' zw *' q2) +' Pb +' (xz +' yz +' zz) *' Dh +' (goal +' ((M0 +' M1 +' M2) <<' 28) +' xx *' E0 +' yx *' E1 +' zx *' E2) *' o729)
def slackL (f : Face) (g : Geo) (x y z : Side) : Nat :=
  Face.rec (motive := fun _ => Nat) (fun hm d0 d1 d2 goal => Geo.rec (motive := fun _ => Nat) (fun t0 t1 t1s t2 c0 c1 c2 q0 p0 q1 p1 q2 p2 A a0 a1 a2 Dl Dh Pb E0 E1 E2 =>
    Side.rec (motive := fun _ => Nat) (fun xc xU xV xw xr x0 x1 x2 x3 x4 x5 x6 x7 x8 xu xv xz xx => Side.rec (motive := fun _ => Nat) (fun yc yU yV yw yr y0 y1 y2 y3 y4 y5 y6 y7 y8 yu yv yz yx =>
      Side.rec (motive := fun _ => Nat) (fun zc zU zV zw zr z0 z1 z2 z3 z4 z5 z6 z7 z8 zu zv zz zx =>
        slackB hm d0 d1 d2 goal t0 t1 t1s t2 c0 c1 c2 q0 p0 q1 p1 q2 p2 A a0 a1 a2 Dl Dh Pb E0 E1 E2 xc xU xV xw xr x0 x1 x2 x3 x4 x5 x6 x7 x8 xu xv xz xx
          yc yU yV yw yr y0 y1 y2 y3 y4 y5 y6 y7 y8 yu yv yz yx (zu +' yv) (xu +' zv) (yu +' xv) zc zU zV zw zr z0 z1 z2 z3 z4 z5 z6 z7 z8 zz zx) z) y) x) g) f
def side3L (l : Bool) (f : Face) (g : Geo) (x y z : Side) : Nat := cond l (slackL f g x y z) (slackA f g x y z)

def or1 (x a : Nat) : Nat := x |' (x <<' a)
def dblL (x a s m m' : Nat) : Nat := or1 (or1 (or1 x a &' m) s &' m') s
def grow (x : Nat) : Nat := cond (x =' 0) 0 (dblL (dblL (dblL x 2 1 kc1 kc2) 18 9 kc3 kc4) 162 81 kc5 kc6)
def childL (p o : Nat) : Nat := grow ((p >>' o) &' km0)
def nine9b (a s c : Nat) : Nat := (c |' (c <<' (4 *' s))) |' (a <<' (8 *' s))
def nine9L (a s : Nat) : Nat := nine9b a s (or1 (or1 a s) (2 *' s))
def scatter9L (a : Nat) : Nat := ((nine9L ((nine9L ((nine9L a 5103) &' kS1) 567) &' kS2) 63) &' ko729)
def pass9L (a slack : Nat) : Bool := cond (a =' 0) true ((fun f => (slack &' f) =' f) (scatter9L (or1 (or1 (or1 a 1) 9) 81) <<' 63))
def flagsL (s : Nat) : Nat := (fun x => (Nat.mod (x &' n2) n3) |' ((Nat.mod (x >>' 35712) n3) <<' 558)) (((((s &' h729) >>' 63) *' g1) >>' 504) &' n1)
def and1 (x a : Nat) : Nat := x &' (x >>' a)
def accL (p : Nat) : Nat := and1 (and1 (and1 p 1) 9) 81
def kwA : Nat := 0x3c1e0f078000000000001e0f0783c000000000000f0783c1e000000000000783c1e0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c1e0f078000000000001e0f0783c000000000000f0783c1e000000000000783c1e0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c1e0f078000000000001e0f0783c000000000000f0783c1e000000000000783c1e0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c1e0f078000000000001e0f0783c000000000000f0783c1e000000000000783c1e0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c1e0f078000000000001e0f0783c000000000000f0783c1e000000000000783c1e0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c1e0f078000000000001e0f0783c000000000000f0783c1e000000000000783c1e0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c1e0f078000000000001e0f0783c000000000000f0783c1e000000000000783c1e0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c1e0f078000000000001e0f0783c000000000000f0783c1e000000000000783c1e0f
def kwB : Nat := 0xcc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633000000000000000000000000000000000000000000000000cc6600000cc6600000006633000006633
def kwC : Nat := 0x55001540055001540000000000000000000000001540055001540055000000000000000000000000055001540055001540000000000000000000000001540055001540055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055001540055001540000000000000000000000001540055001540055000000000000000000000000055001540055001540000000000000000000000001540055001540055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055001540055001540000000000000000000000001540055001540055000000000000000000000000055001540055001540000000000000000000000001540055001540055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055001540055001540000000000000000000000001540055001540055000000000000000000000000055001540055001540000000000000000000000001540055001540055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055001540055001540000000000000000000000001540055001540055000000000000000000000000055001540055001540000000000000000000000001540055001540055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055001540055001540000000000000000000000001540055001540055000000000000000000000000055001540055001540000000000000000000000001540055001540055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055001540055001540000000000000000000000001540055001540055000000000000000000000000055001540055001540000000000000000000000001540055001540055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055001540055001540000000000000000000000001540055001540055000000000000000000000000055001540055001540000000000000000000000001540055001540055
def k729 : Nat := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def or3 (x a b c : Nat) : Nat := or1 (or1 (or1 x a) b) c
/-- the eight children of the mask q at once, child i in the bits from 1152 i on -/
def wideL (q : Nat) : Nat := or3 (or3 (or3 (or3 (q &' k729) 1148 2268 4284 &' kwA) 2 18 162 &' kwB) 1 9 81 &' kwC) 1 9 81
def kid (w s : Nat) : Nat := (w >>' s) &' k729
def walkD (h0 h1 h2 h3 h4 h5 h6 h7 : Tree1 → Tree1 → Tree1 → Nat → Bool) (x0 x1 y0 y1 z0 z1 : Tree1) (w : Nat) : Bool :=
  h0 x0 y0 z0 (w &' k729) && h1 x0 y0 z1 (kid w 1152) && h2 x0 y1 z0 (kid w 2304) && h3 x0 y1 z1 (kid w 3456) &&
  h4 x1 y0 z0 (kid w 4608) && h5 x1 y0 z1 (kid w 5760) && h6 x1 y1 z0 (kid w 6912) && h7 x1 y1 z1 (kid w 8064)
def walkC (h0 h1 h2 h3 h4 h5 h6 h7 : Tree1 → Tree1 → Tree1 → Nat → Bool) (x0 x1 y0 y1 z0 z1 : Tree1) (s a q : Nat) : Bool :=
  pass9L a s && cond (q =' 0) true (walkD h0 h1 h2 h3 h4 h5 h6 h7 x0 x1 y0 y1 z0 z1 (wideL q))
def walkB (f : Nat → Nat → Nat → Bool) (ok dead m s : Nat) : Bool := (fun a => f s a (Nat.xor m (m &' (a |' dead)))) ((accL (flagsL s) &' ok) &' m)
def walkL (l : Bool) (f : Face) (a0 a1 a2 : Way) (t : Tree3) : Tree1 → Tree1 → Tree1 → Nat → Bool :=
  Tree3.rec (motive := fun _ => Tree1 → Tree1 → Tree1 → Nat → Bool) (fun _ _ _ m => m =' 0)
    (fun g ok dead _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 x y z m => cond (m =' 0) true
      (x.look fun rx x0 x1 => y.look fun ry y0 y1 => z.look fun rz z0 z1 =>
        walkB (walkC h0 h1 h2 h3 h4 h5 h6 h7 x0 x1 y0 y1 z0 z1) ok dead m (side3L l f g (get0 rx a0) (get1 ry a1) (get2 rz a2)))) t
end Node10
