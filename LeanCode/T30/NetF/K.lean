module
public import T30.Net.KC

/-! Kernel part of the pieces that use the cell through one quadratic form.

The matrix of a piece proves `∑ P + b |Pd|² ≥ α |d|²` for all aligned `d` in the ball (`Cert.shapeOk`: the two functions of the
piece are `⟨P₁, d⟩` and `⟨P₂, d⟩`, and `g = -b l`). The cell of the centre is used only in `Cells`: linear combinations of the
bisecting planes bound `⟨a P₁ + b P₂, d⟩` and the work of the force on shells of `|d|²`. -/

@[expose] public section
namespace Net
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open CAP T30.Ball.Cert

/-- The two functions of the piece have no constants, and `g = -h l`. -/
noncomputable def Cert.shapeOk (Z : Cert) : Bool :=
  and (Nat.beq Z.K.nl 2) (and (Int.beq' Z.K.c0 0) (and (Nat.beq Z.K.lam 0) (allB (fun a => and (Int.beq' (Z.K.lc a) 0)
    (allB (fun r => Int.beq' (dec 96 90 Z.K.g (Nat.add (Nat.mul (Nat.add (Nat.mul 3 Z.K.n) 1) a) r))
      (Int.neg (Int.mul (Int.ofNat Z.K.h) (dec 40 40 Z.K.l (Nat.add (Nat.mul (Nat.add (Nat.mul 3 Z.K.n) 1) a) r))))) (Nat.add (Nat.mul 3 Z.K.n) 1))) 2)))

/-- A bisecting plane: the copy `± Q C_b τ`. With `ball` the centre is the minimizer and its ball is used. -/
structure Plane where
  b : Nat
  tau : Nat
  q : Nat
  neg : Bool
  ball : Bool

/-- A combination of the planes: a bound of `⟨a P₁ + b P₂ + g f, d⟩`, `f` the row of the force; units `2⁻²⁰` in `a, b, g` and in
the multipliers, `2⁻³⁴` in `c0` and `s`, `2⁻²⁰` in `c1`. It says: value `≤ (c0 + s |d|) 2⁻³⁴ + c1 |d|² / 2`. -/
structure Comb where
  a : Int
  b : Int
  g : Int
  js : List (Nat × Nat)
  c0 : Int
  c1 : Nat
  s : Nat

/-- A shell `lo ≤ |d|² ≤ hi`, units `2⁻³⁴`, `r ≥ √hi`. It is empty by the combination `e`, or the directions `k` have the bounds
`h` by the combinations `slot 12 e k`, `|Pd|²` costs at most `q`, and the force is bounded by the combination `f`. -/
structure Shell where
  lo : Nat
  hi : Nat
  r : Nat
  empty : Bool
  e : Nat
  f : Nat
  h : Nat
  q : Nat

/-- The data of a cell. The rows `0 .. m-1` of `l` are the planes, the row `m` is the force. -/
structure Cells where
  m : Nat
  l : Nat
  P : Nat → Plane
  /-- the radius of the ball of the minimizer, units `2⁻³⁴` -/
  ball : Nat
  ne : Nat
  E : Nat → Comb
  /-- number of the directions, their coordinates with 24 bits each, the squared cosine times `2⁴⁰` and the tangent times `2²⁰` -/
  nd : Nat
  dir : Nat
  ka : Nat
  ta : Nat
  ns : Nat
  S : Nat → Shell
  /-- the lower end of the cleared interval, units `2⁻³⁴` -/
  lo : Nat
  /-- the energy gap, units `2⁻⁶⁸` -/
  gap : Int

section
variable (Z : Cert) (W : Cells)

/-- The certificate with the rows of the cell. -/
noncomputable def Cert.rows (Z : Cert) (W : Cells) : Cert :=
  ⟨⟨Z.K.n, Z.K.xs, Z.K.os, Z.K.D, Z.K.chi, Nat.add W.m 1, W.l, Z.K.g, Z.K.h, Z.K.c0, Z.K.lam, Z.K.nu⟩, Z.P, Z.cols, Z.T, Z.ss, Z.nc, Z.F,
    Z.lo, Z.hi, Z.sep, Z.eU, Z.still⟩

/-- The row `j` is the plane `P j`. -/
noncomputable def Cells.planeOk (xc : Nat → Nat) (m j : Nat) : Bool :=
  let R := Z.rows W
  Plane.rec (motive := fun _ => Bool) (fun b tau q neg ball => and (Nat.blt b m) (and (permOk Z.K.n tau) (and (Int.ble' 1 (quatN q))
      (and (allB (fun i => nearOk (quatN q) (R.K.lV j i) (xPt Z.K.xs i) (quat q neg (xPt (xc b) (slot 6 tau i)))) Z.K.n)
        (cond ball
          (and (Nat.beq b 0) (Int.ble' (Int.add (R.K.sqL j) (Int.mul 819 (pw 35)))
            (Int.add (Int.mul (R.K.lc j) (pw 35)) (Int.mul (Int.ofNat W.ball) (pw 34)))))
          (Int.ble' (Int.add (R.K.sqL j) (Int.mul 819 (pw 35))) (Int.mul (R.K.lc j) (pw 35)))))))) (W.P j)

/-- The sum over the multipliers of a combination. -/
noncomputable def sumJ (f : Nat → Nat → Int) (js : List (Nat × Nat)) : Int :=
  List.rec (motive := fun _ => Int) (Int.ofNat 0) (fun p _ ih => Int.add (f p.1 p.2) ih) js
noncomputable def allJ (f : Nat → Nat → Bool) (js : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun p _ ih => and (f p.1 p.2) ih) js

/-- The entry `r` of the rest `a P₁ + b P₂ + g f + ∑ λ_j W_j`, units `2⁻⁵⁴`. -/
noncomputable def Cells.rest (C : Comb) (r : Nat) : Int :=
  let w := Nat.add (Nat.mul 3 Z.K.n) 1
  Int.add (Int.add (Int.add (Int.mul C.a (dec 40 40 Z.K.l r)) (Int.mul C.b (dec 40 40 Z.K.l (Nat.add w r))))
    (Int.mul C.g (dec 40 40 W.l (Nat.add (Nat.mul w W.m) r))))
    (sumJ (fun j k => Int.mul (Int.ofNat k) (dec 40 40 W.l (Nat.add (Nat.mul w j) r))) C.js)

noncomputable def Cells.combOk (k : Nat) : Bool :=
  let C := W.E k
  let w := Nat.add (Nat.mul 3 Z.K.n) 1
  and (allJ (fun j _ => Nat.blt j W.m) C.js)
    (and (Int.ble' (sumJ (fun j k => Int.mul (Int.ofNat k) (dec 40 40 W.l (Nat.add (Nat.mul w j) (Nat.mul 3 Z.K.n)))) C.js) C.c0)
      (and (Int.ble' (sumJ (fun j k => cond (W.P j).ball (Int.ofNat k) (Int.ofNat 0)) C.js) (Int.ofNat C.c1))
        (Int.ble' (sumN intAr (fun r => let x := W.rest Z C r; Int.mul x x) (Nat.mul 3 Z.K.n)) (Int.ofNat (Nat.mul C.s C.s)))))

/-- The direction `k`. -/
noncomputable def Cells.da (k : Nat) : Int := dec 24 24 W.dir (Nat.mul 2 k)
noncomputable def Cells.db (k : Nat) : Int := dec 24 24 W.dir (Nat.add (Nat.mul 2 k) 1)
/-- The neighbour `j` of the direction `k`, on the side `s = ± 1`. -/
noncomputable def Cells.sideOk (k j : Nat) (s : Int) : Bool :=
  let a := W.da k; let b := W.db k; let c := W.da j; let d := W.db j
  let x := Int.mul s (Int.sub (Int.mul a d) (Int.mul b c))
  let y := Int.sub (Int.add (Int.mul a a) (Int.mul b b)) (Int.add (Int.mul a c) (Int.mul b d))
  and (Nat.blt j W.nd) (and (Int.ble' 1 x) (and (Int.ble' 1 y) (Int.ble' (Int.mul y (pw 20)) (Int.mul (Int.ofNat W.ta) x))))
noncomputable def Cells.dirOk (k : Nat) : Bool :=
  and (W.sideOk k (cond (Nat.beq (Nat.add k 1) W.nd) 0 (Nat.add k 1)) 1)
    (and (W.sideOk k (cond (Nat.beq k 0) (Nat.sub W.nd 1) (Nat.sub k 1)) (-1))
      (Int.ble' (Int.mul (Int.ofNat W.ka) (Int.add (pw 40) (Int.ofNat (Nat.mul W.ta W.ta))))
        (Int.mul (Int.add (Int.mul (W.da k) (W.da k)) (Int.mul (W.db k) (W.db k))) (pw 40))))

/-- The value of a combination at the upper end of a shell, units `2⁻⁶⁸`. -/
noncomputable def Comb.top (C : Comb) (T : Shell) : Int :=
  Int.add (Int.add (Int.mul C.c0 (pw 34)) (Int.ofNat (Nat.mul C.s T.r))) (Int.mul (Int.ofNat (Nat.mul C.c1 T.hi)) (pw 33))
/-- The inequality of the form at `|d|² = t 2⁻³⁴`, units `2⁻⁸⁸`. -/
noncomputable def Cells.endOk (T : Shell) (t : Nat) : Bool :=
  let α := Int.mul (Int.sub Z.K.D.la 401) (Int.mul (Int.ofNat t) (pw 34))
  cond Z.still (Int.ble' (Int.add 1 (Int.ofNat T.q)) α)
    (let F := W.E T.f;
      Int.ble' (Int.add (Int.add (Int.add (Int.add 1 (Int.ofNat T.q)) (Int.mul (Int.add F.c0 (Int.ofNat (Nat.mul 27 T.r))) (pw 34))) (Int.ofNat (Nat.mul F.s T.r)))
        (Int.mul (Int.ofNat (Nat.mul F.c1 t)) (pw 33))) (Int.add (Int.mul W.gap (pw 20)) α))
noncomputable def Cells.shellOk (k : Nat) : Bool :=
  let T := W.S k
  and (Nat.ble (Nat.mul T.hi (Nat.pow 2 34)) (Nat.mul T.r T.r))
    (cond T.empty
      (let C := W.E T.e;
        and (Nat.blt T.e W.ne) (and (Int.beq' C.a 0) (and (Int.beq' C.b 0) (and (Int.beq' C.g 0) (Int.ble' (Int.add 1 (C.top T)) 0)))))
      (and (allB (fun i => let C := W.E (slot 12 T.e i);
          and (Nat.blt (slot 12 T.e i) W.ne) (and (Int.beq' C.a (W.da i)) (and (Int.beq' C.b (W.db i)) (and (Int.beq' C.g 0)
            (Int.ble' (C.top T) (Int.mul (Int.ofNat T.h) (pw 34))))))) W.nd)
        (and (Nat.ble (Nat.mul Z.K.h (Nat.mul T.h T.h)) (Nat.mul (Nat.mul T.q W.ka) (Nat.pow 2 20)))
          (and (cond Z.still true (let F := W.E T.f; and (Nat.blt T.f W.ne) (and (Int.beq' F.a 0) (and (Int.beq' F.b 0) (Int.beq' F.g (pw 20))))))
            (and (W.endOk Z T T.lo) (W.endOk Z T T.hi))))))
/-- The shells have no gap between `W.lo` and `Z.hi`. -/
noncomputable def Cells.chainOk : Bool :=
  and (Nat.blt 0 W.ns) (and (Nat.ble (W.S 0).lo W.lo) (and (Nat.ble Z.hi (W.S (Nat.sub W.ns 1)).hi)
    (allB (fun k => Nat.ble (W.S (Nat.add k 1)).lo (W.S k).hi) (Nat.sub W.ns 1))))

/-- The gap is below `(1 + 2γ) (E(C) - E(X))`. -/
noncomputable def Cells.gapOk : Bool :=
  and (Int.ble' 1 W.gap) (Int.ble' (Int.mul W.gap (pw 26))
    (Int.mul (Int.ofNat (Nat.add (Nat.pow 2 30) (Nat.mul 2 Z.T.g))) (Int.sub (Int.ofNat Z.lowSum) (Int.ofNat Z.eU))))
noncomputable def Cells.sizeOk : Bool :=
  and (Nat.blt 0 W.nd) (and (Nat.blt 0 W.ka) (Nat.ble W.m 200))
end
end Net
