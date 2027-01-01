module
public import T30.R5.K

/-! Kernel part of the certificate of one piece (`Init` only), for any number `n` of points. To the polynomials of the
piece are added: the products `∑ₐ lₐ gₐ` of linear functions, and the feature `1` of the big matrix. -/

@[expose] public section
namespace Net
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open CAP T30.Ball.Cert

/-- The data of a piece. A row of `l` and of `g` has the `3 n` coefficients of a linear function and then its constant;
units `2⁻³⁴` in `l` (40 bits) and `2⁻⁷⁴` in `g` (96 bits). `h` has the `nl²` multipliers in units `2⁻⁴⁰`. -/
structure Piece where
  n : Nat
  /-- the coordinates of the centre, 37 bits each, units `2⁻³⁴` -/
  xs : Nat
  /-- the classes of the pairs, 9 bits each -/
  os : Nat
  D : Dat
  /-- the feature `1` is used -/
  chi : Bool
  nl : Nat
  l : Nat
  g : Nat
  h : Nat
  /-- the constant in units `2⁻¹⁷¹` -/
  c0 : Int
  /-- the bound of the linear coefficients -/
  lam : Nat
  /-- the price of the force -/
  nu : Nat

section
variable {α : Type} (A : Ar α) (K : Piece)

noncomputable def Piece.xP (i : Nat) : V3 Int :=
  ⟨dec 37 37 K.xs (Nat.mul 3 i), dec 37 37 K.xs (Nat.add (Nat.mul 3 i) 1), dec 37 37 K.xs (Nat.add (Nat.mul 3 i) 2)⟩
noncomputable def Piece.cls (i j : Nat) : Nat := CAP.slot 9 K.os (Nat.add (Nat.mul K.n i) j)
noncomputable def Piece.ptD (i : Nat) : PtD := ⟨K.xP i, CAP.slot 288 K.D.u i⟩
/-- The order of the big matrix. -/
noncomputable def Piece.ord : Nat := Nat.add (Nat.mul 9 K.n) (cond K.chi 1 0)
/-- The slot of the diagonal entry of row `a` of the big matrix. -/
noncomputable def Piece.offM (a : Nat) : Nat := Nat.sub (Nat.mul a K.ord) (Nat.div (Nat.mul a (Nat.sub a 1)) 2)
/-- `k` slots of row `a`, from the column `b`. -/
noncomputable def Piece.cutM (a b k : Nat) : Nat :=
  Nat.land (Nat.shiftRight K.D.rows (Nat.mul K.D.W.w (Nat.add (K.offM a) (Nat.sub b a)))) (CAP.mask (Nat.mul K.D.W.w k))
noncomputable def Piece.prD (i j : Nat) : PrD :=
  ⟨CAP.slot 484 K.D.b (K.cls i j), CAP.slot 13068 (K.D.y i) (Nat.sub (Nat.sub j i) 1), 68719476752,
    fun m => K.cutM (Nat.add (Nat.mul 9 i) m) (Nat.mul 9 j) 9⟩
noncomputable def Piece.diD (i m : Nat) : Nat :=
  K.cutM (Nat.add (Nat.mul 9 i) m) (Nat.add (Nat.mul 9 i) m) (Nat.sub 9 m)
/-- The entry of the last column in row `a`. -/
noncomputable def Piece.last (a : Nat) : Int :=
  cond K.chi (dec K.D.W.w K.D.W.a (K.cutM a (Nat.mul 9 K.n) 1) 0) (Int.ofNat 0)

/-- The part of the function `a` at the point `i`: `l` and `g`. -/
noncomputable def lP (a i : Nat) (u : V3 α) : α :=
  dots A 40 40 K.l [u.x, u.y, u.z] (Nat.add (Nat.mul (Nat.add (Nat.mul 3 K.n) 1) a) (Nat.mul 3 i))
noncomputable def gP (a i : Nat) (u : V3 α) : α :=
  dots A 96 90 K.g [u.x, u.y, u.z] (Nat.add (Nat.mul (Nat.add (Nat.mul 3 K.n) 1) a) (Nat.mul 3 i))
/-- The constants. -/
noncomputable def Piece.lc (a : Nat) : Int := dec 40 40 K.l (Nat.add (Nat.mul (Nat.add (Nat.mul 3 K.n) 1) a) (Nat.mul 3 K.n))
noncomputable def Piece.gc (a : Nat) : Int := dec 96 90 K.g (Nat.add (Nat.mul (Nat.add (Nat.mul 3 K.n) 1) a) (Nat.mul 3 K.n))

/-- The products at two points and at one point, units `2⁻¹⁰⁸`. -/
noncomputable def qP (i j : Nat) (u v : V3 α) : α :=
  sumN A (fun a => A.add (A.mul (lP A K a i u) (gP A K a j v)) (A.mul (gP A K a i u) (lP A K a j v))) K.nl
noncomputable def sP (i : Nat) (u : V3 α) : α :=
  sumN A (fun a => A.mul (lP A K a i u) (gP A K a i u)) K.nl

/-- The pair polynomial: its part that depends on both points. -/
noncomputable def pairP (i j : Nat) (u v : V3 α) : α :=
  A.sub (hP A K.D.W (K.ptD i) (K.ptD j) (K.prD i j) u v) (A.mul (A.int (pw 63)) (qP A K i j u v))

/-- The six products of the coordinates against the last column. -/
noncomputable def lastP (i : Nat) (u : V3 α) : α :=
  A.add (A.add (A.add (A.add (A.add (A.mul (A.int (K.last (Nat.add (Nat.mul 9 i) 3))) (A.mul u.x u.x))
    (A.mul (A.int (K.last (Nat.add (Nat.mul 9 i) 4))) (A.mul u.x u.y)))
    (A.mul (A.int (K.last (Nat.add (Nat.mul 9 i) 5))) (A.mul u.x u.z)))
    (A.mul (A.int (K.last (Nat.add (Nat.mul 9 i) 6))) (A.mul u.y u.y)))
    (A.mul (A.int (K.last (Nat.add (Nat.mul 9 i) 7))) (A.mul u.y u.z)))
    (A.mul (A.int (K.last (Nat.add (Nat.mul 9 i) 8))) (A.mul u.z u.z))

/-- The one-point polynomial without its linear part. -/
noncomputable def oneP (i : Nat) (u : V3 α) : α :=
  A.sub (A.sub (A.add (ptP A K.D.W K.D.R2 K.D.la (K.ptD i) (K.diD i) u)
    (sumN A (fun j => cond (Nat.blt i j) (zP A K.D.W (K.ptD i) (K.ptD j) (K.prD i j) u (zero3 A))
      (cond (Nat.blt j i) (zP A K.D.W (K.ptD j) (K.ptD i) (K.prD j i) (zero3 A) u) (A.int (Int.ofNat 0)))) K.n))
    (A.mul (A.int (pw 63)) (sP A K i u))) (A.mul (A.int (pw 137)) (lastP A K i u))
end

section
variable (K : Piece)

noncomputable def Piece.mixOk (i j : Nat) : Bool :=
  small 216 145 1077 (pairP intAr K i j (at3 216 17 36 44) (at3 216 75 193 269))
noncomputable def Piece.oneOk (i : Nat) : Bool :=
  small 216 145 101 (oneP intAr K i (at3 216 1 5 25))

/-- All `k < n` pass. -/
noncomputable def allB (f : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => Bool.rec (motive := fun _ => Bool) false (f k) ih) n

/-- The row `i` of the pairs. -/
noncomputable def Piece.rowOk (i : Nat) : Bool :=
  allB (fun j => cond (Nat.blt i j) (K.mixOk i j) true) K.n

/-- The linear coefficient `m` of the point `i`. -/
noncomputable def Piece.linI (i m : Nat) : Int :=
  Int.add (Int.mul (pw 137) (K.last (Nat.add (Nat.mul 9 i) m)))
    (Int.mul (pw 63) (sumN intAr (fun a => Int.add
      (Int.mul (K.lc a) (dec 96 90 K.g (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.mul 3 K.n) 1) a) (Nat.mul 3 i)) m)))
      (Int.mul (K.gc a) (dec 40 40 K.l (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.mul 3 K.n) 1) a) (Nat.mul 3 i)) m)))) K.nl))

/-- The constant that is left. -/
noncomputable def Piece.kap : Int :=
  Int.sub (Int.sub K.c0 (Int.mul (pw 63) (sumN intAr (fun a => Int.mul (K.lc a) (K.gc a)) K.nl)))
    (Int.mul (pw 137) (K.last (Nat.mul 9 K.n)))

noncomputable def Piece.linOk : Bool :=
  allB (fun i => allB (fun m => Nat.ble (Int.natAbs (K.linI i m)) K.lam) 3) K.n
noncomputable def Piece.endOk : Bool :=
  Int.rec (motive := fun _ => Bool) (fun k => Nat.ble (Nat.pow (Nat.add (Nat.mul 10 K.lam) K.nu) 2)
      (Nat.mul (Nat.mul 4 k) (Nat.mul (Int.toNat (Int.sub K.D.la 401)) (Nat.pow 2 151))))
    (fun _ => false) K.kap && Int.ble' 401 K.D.la

/-- `g = h l`, entry by entry. -/
noncomputable def Piece.gOk (a : Nat) : Bool :=
  allB (fun r => Int.beq' (dec 96 90 K.g (Nat.add (Nat.mul (Nat.add (Nat.mul 3 K.n) 1) a) r))
    (sumN intAr (fun b => Int.mul (Int.ofNat (CAP.slot 48 K.h (Nat.add (Nat.mul K.nl a) b)))
      (dec 40 40 K.l (Nat.add (Nat.mul (Nat.add (Nat.mul 3 K.n) 1) b) r))) K.nl)) (Nat.add (Nat.mul 3 K.n) 1)
end
end Net
