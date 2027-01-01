module
public import T30.Net.K
public import T30.R5.Meta
public import T30.Ball.Kernel

/-! Kernel checks (`Init` only) of the geometry of a centre: chords, energy, force, frame and the linear functions. -/

@[expose] public section
namespace Net
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open CAP T30.Ball.Cert

/-- The point `i` of packed coordinates. -/
noncomputable def xPt (xs i : Nat) : V3 Int :=
  ⟨dec 37 37 xs (Nat.mul 3 i), dec 37 37 xs (Nat.add (Nat.mul 3 i) 1), dec 37 37 xs (Nat.add (Nat.mul 3 i) 2)⟩
noncomputable def dI (u v : V3 Int) : Int := dot3 intAr u v
noncomputable def subI (u v : V3 Int) : V3 Int := sub3 intAr u v

/-- The integer points have length `2³⁴` up to `1`. -/
noncomputable def unitOk (xs n : Nat) : Bool :=
  allB (fun i => Nat.ble (Int.natAbs (Int.sub (dI (xPt xs i) (xPt xs i)) (pw 68))) 34359738367) n

/-- A linear function of a piece. -/
inductive Fn where
  /-- a constant that is large enough for all displacements -/
  | free
  /-- `|d|² ≥ lo` -/
  | low
  /-- `|d|² ≤ hi` -/
  | high
  /-- the bisecting plane of the copy `± Q (C b) ∘ τ`, with `Q` from a quaternion -/
  | cut (b tau q : Nat) (neg : Bool)

/-- The data of a cleared interval around the centre `K.xs`. -/
structure Cert where
  K : Piece
  P : CAP.BallPSD.Params
  cols : Nat
  T : Table
  /-- the chords of the classes, 32 bits each, units `2⁻³⁰` -/
  ss : Nat
  nc : Nat
  F : Nat → Fn
  /-- the interval of `|d|²`, units `2⁻³⁴` -/
  lo : Nat
  hi : Nat
  /-- the separation, units `10⁻¹¹` -/
  sep : Nat
  /-- an upper bound of the energy of the minimizer, units `2⁻⁶⁴` -/
  eU : Nat
  /-- the centre is the minimizer -/
  still : Bool

section
variable (Z : Cert)

noncomputable def Cert.S (k : Nat) : Nat := CAP.slot 32 Z.ss k

/-- The chords and their classes. -/
noncomputable def Cert.chordOk (i : Nat) : Bool :=
  allB (fun j => cond (Nat.blt i j)
    (and (Nat.blt (Z.K.cls i j) Z.nc)
      (frcN (Z.S (Z.K.cls i j)) fun s => frcN (Int.toNat (dI (subI (xPt Z.K.xs i) (xPt Z.K.xs j)) (subI (xPt Z.K.xs i) (xPt Z.K.xs j)))) fun d =>
        and (Nat.ble (Nat.pow (Nat.add (Nat.mul 16 s) 4) 2) d) (Nat.ble d (Nat.pow (Nat.add (Nat.mul 16 s) 27) 2)))) true) Z.K.n

/-- The scalar inequality of a class. -/
noncomputable def Cert.classOk (k : Nat) : Bool :=
  and (Nat.beq (Z.T.row k).S (Z.S k)) (and (Nat.ble (Z.T.row k).lo Z.sep) (and (Nat.beq (Z.T.row k).hi 200000000000) (rowOK Z.T Z.K.D k)))

/-- `2³⁰ s⁻³` for a chord `s` of the class. -/
noncomputable def cube (s : Nat) : Nat := Nat.div (Nat.pow 2 120) (Nat.pow s 3)
noncomputable def Cert.cubeOk (k : Nat) : Bool :=
  and (Nat.blt 0 (Z.S k)) (and (Nat.ble (cube (Z.S k)) (Nat.add (cube (Nat.add (Z.S k) 2)) 63)) (Nat.ble (cube (Z.S k)) (Nat.pow 2 34)))

/-- The lower bound of the energy, units `2⁻⁶⁴`. -/
noncomputable def Cert.low (i : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j ih => cond (Nat.blt i j)
    (Nat.add ih (Nat.div (Nat.pow 2 94) (Nat.add (Z.S (Z.K.cls i j)) 2))) ih) Z.K.n
noncomputable def Cert.lowSum : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i ih => Nat.add ih (Z.low i)) Z.K.n
noncomputable def Cert.energyOk : Bool :=
  Int.ble' (Int.mul Z.K.c0 (pw 30)) (Int.mul (Int.mul (Int.ofNat (Nat.add (Nat.pow 2 30) (Nat.mul 2 Z.T.g)))
    (Int.sub (Int.ofNat Z.lowSum) (Int.ofNat Z.eU))) (pw 107)) && Int.ble' 1 Z.K.c0

/-- The force, up to a factor `2⁶⁴` and up to its radial part. -/
noncomputable def Cert.pull (i : Nat) : V3 Int :=
  Nat.rec (motive := fun _ => V3 Int) ⟨0, 0, 0⟩ (fun j ih => cond (Nat.beq i j) ih
    (add3 intAr ih (let r := Int.ofNat (cube (Z.S (cond (Nat.blt i j) (Z.K.cls i j) (Z.K.cls j i))));
      ⟨Int.mul r (xPt Z.K.xs j).x, Int.mul r (xPt Z.K.xs j).y, Int.mul r (xPt Z.K.xs j).z⟩))) Z.K.n
noncomputable def pullOk (w x : V3 Int) (t : Int) : Bool :=
  and (Nat.ble (Int.natAbs t) (Nat.pow 2 38)) (and (Nat.ble (Int.natAbs (Int.sub w.x (Int.mul t x.x))) (Nat.pow 2 40))
    (and (Nat.ble (Int.natAbs (Int.sub w.y (Int.mul t x.y))) (Nat.pow 2 40))
      (Nat.ble (Int.natAbs (Int.sub w.z (Int.mul t x.z))) (Nat.pow 2 40))))
noncomputable def Cert.forceOk (i : Nat) : Bool :=
  pullOk (Z.pull i) (xPt Z.K.xs i) (Int.ediv (dI (Z.pull i) (xPt Z.K.xs i)) (pw 68))
/-- The price of the force. -/
noncomputable def Cert.nuOk : Bool := Nat.ble (Nat.mul (Nat.mul 216 (Nat.pow 2 117)) (Nat.add (Nat.pow 2 30) Z.T.g)) Z.K.nu

/-! ### The linear functions -/

/-- The coefficients of the function `a` at the point `i`. -/
noncomputable def Piece.lV (K : Piece) (a i : Nat) : V3 Int :=
  ⟨dec 40 40 K.l (Nat.add (Nat.mul (Nat.add (Nat.mul 3 K.n) 1) a) (Nat.mul 3 i)),
    dec 40 40 K.l (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.mul 3 K.n) 1) a) (Nat.mul 3 i)) 1),
    dec 40 40 K.l (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.mul 3 K.n) 1) a) (Nat.mul 3 i)) 2)⟩
/-- The sum of the squares of the coefficients. -/
noncomputable def Piece.sqL (K : Piece) (a : Nat) : Int := sumN intAr (fun i => dI (K.lV a i) (K.lV a i)) K.n

/-- The entries of `|q|² Q` for the quaternion `q`. -/
noncomputable def quat (q : Nat) (neg : Bool) (v : V3 Int) : V3 Int :=
  let w := dec 40 40 q 0; let x := dec 40 40 q 1; let y := dec 40 40 q 2; let z := dec 40 40 q 3
  let r : V3 Int :=
    ⟨(w * w + x * x - y * y - z * z) * v.x + 2 * (x * y - w * z) * v.y + 2 * (x * z + w * y) * v.z,
      2 * (x * y + w * z) * v.x + (w * w - x * x + y * y - z * z) * v.y + 2 * (y * z - w * x) * v.z,
      2 * (x * z - w * y) * v.x + 2 * (y * z + w * x) * v.y + (w * w - x * x - y * y + z * z) * v.z⟩
  cond neg ⟨-r.x, -r.y, -r.z⟩ r
noncomputable def quatN (q : Nat) : Int :=
  dec 40 40 q 0 * dec 40 40 q 0 + dec 40 40 q 1 * dec 40 40 q 1 + dec 40 40 q 2 * dec 40 40 q 2 + dec 40 40 q 3 * dec 40 40 q 3

/-- `N v` is near `N x - r`. -/
noncomputable def nearOk (N : Int) (v x r : V3 Int) : Bool :=
  let b := Int.mul 4 N
  and (Int.ble' (Int.natAbs (Int.sub (Int.mul N v.x) (Int.sub (Int.mul N x.x) r.x))) b)
    (and (Int.ble' (Int.natAbs (Int.sub (Int.mul N v.y) (Int.sub (Int.mul N x.y) r.y))) b)
      (Int.ble' (Int.natAbs (Int.sub (Int.mul N v.z) (Int.sub (Int.mul N x.z) r.z))) b))

noncomputable def eqV (v x : V3 Int) (k : Int) : Bool :=
  and (Int.beq' v.x (Int.mul k x.x)) (and (Int.beq' v.y (Int.mul k x.y)) (Int.beq' v.z (Int.mul k x.z)))

/-- The packed permutation, 6 bits each, with inverse in the upper half. -/
noncomputable def permOk (n tau : Nat) : Bool :=
  allB (fun i => and (Nat.blt (slot 6 tau i) n) (and (Nat.beq (slot 6 tau (Nat.add n (slot 6 tau i))) i)
    (and (Nat.blt (slot 6 tau (Nat.add n i)) n) (Nat.beq (slot 6 tau (slot 6 tau (Nat.add n i))) i)))) n

/-- The function `a` is nonnegative; `xc b` are the coordinates of the centre `b`, `m` is the number of centres. -/
noncomputable def Cert.fnOk (xc : Nat → Nat) (m a : Nat) : Bool :=
  Fn.rec (motive := fun _ => Bool)
    (and (Int.ble' 0 (Z.K.lc a)) (Int.ble' (Int.mul (Z.K.sqL a) (Int.ofNat Z.hi)) (Int.mul (Int.mul (Z.K.lc a) (Z.K.lc a)) (pw 34))))
    (and (allB (fun i => eqV (Z.K.lV a i) (xPt Z.K.xs i) (-2)) Z.K.n) (Int.ble' (Int.sub 23 (Int.ofNat Z.lo)) (Z.K.lc a)))
    (and (allB (fun i => eqV (Z.K.lV a i) (xPt Z.K.xs i) 2) Z.K.n) (Int.ble' (Int.add 23 (Int.ofNat Z.hi)) (Z.K.lc a)))
    (fun b tau q neg => and (Nat.blt b m) (and (permOk Z.K.n tau) (and (Int.ble' 1 (quatN q))
      (and (allB (fun i => nearOk (quatN q) (Z.K.lV a i) (xPt Z.K.xs i) (quat q neg (xPt (xc b) (slot 6 tau i)))) Z.K.n)
        (Int.ble' (Int.add (Z.K.sqL a) (Int.mul 819 (pw 35))) (Int.mul (Z.K.lc a) (pw 35)))))))
    (Z.F a)

/-- The sizes. -/
noncomputable def Cert.sizeOk : Bool :=
  and (Nat.ble 1 Z.K.D.W.a) (and (Nat.ble Z.K.D.W.a 60) (and (Nat.ble (Int.natAbs Z.K.D.R2) (Nat.pow 2 20))
    (and (Nat.ble (Int.natAbs Z.K.D.la) (Nat.pow 2 20)) (and (Nat.ble Z.K.n 32) (and (Nat.ble Z.K.nl 64)
      (and (Nat.beq Z.P.n Z.K.ord) (and (Nat.beq Z.K.D.W.w Z.P.w) (and (Nat.beq Z.K.D.W.a Z.P.a)
        (and (Nat.ble (Nat.mul 3 Z.hi) (Nat.pow 2 34)) (and (Int.ble' (Int.ofNat Z.hi) (Int.mul Z.K.D.R2 (pw 18)))
          (and (Nat.beq Z.T.V (Nat.mul Z.hi (Nat.pow 2 51))) (Nat.ble Z.T.g 1073741824))))))))))))

/-- The frame `∑ᵢ xᵢ xᵢᵀ`, with the bound `al / 2²⁰`. -/
noncomputable def frameOk (xs n al : Nat) : Bool :=
  let e := fun f g : V3 Int → Int => sumN intAr (fun i => Int.mul (f (xPt xs i)) (g (xPt xs i))) n
  let b := Nat.add (Nat.mul al (Nat.pow 2 48)) (Nat.mul n (Nat.pow 2 38))
  let xy := Int.natAbs (e V3.x V3.y); let xz := Int.natAbs (e V3.x V3.z); let yz := Int.natAbs (e V3.y V3.z)
  and (Int.ble' (Int.ofNat (Nat.add (Nat.add xy xz) b)) (e V3.x V3.x))
    (and (Int.ble' (Int.ofNat (Nat.add (Nat.add xy yz) b)) (e V3.y V3.y)) (Int.ble' (Int.ofNat (Nat.add (Nat.add xz yz) b)) (e V3.z V3.z)))
end
end Net
