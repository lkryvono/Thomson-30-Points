module
public import T30.CAP.Interval.Kernel
/-!
# Intervals with 440 binary digits

The operations of `SignedBase` with 440 instead of 177 binary digits, for the decimals of the theorem.
-/

@[expose] public section
set_option autoImplicit false
namespace T30.Shape.DigitBase
def magnitude (a b : Nat) := Nat.add (Nat.sub a b) (Nat.sub b a)
open CAP CAP.Interval
noncomputable section
abbrev Ball := Nat × Nat × Bool
abbrev Vec := Ball × Ball × Ball
def p : Nat := 440
def scale : Nat := Nat.shiftLeft 1 p
def bias : Nat := Nat.shiftLeft 1 500

def allN (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i a => a && f i) n
def sumN (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i a => Nat.add a (f i)) n

def zero : Ball := (bias,0,true)
def one : Ball := (Nat.add bias scale,0,true)
def add := fadd bias
def sub := fsub bias
def mul := fmul p bias
def intBall (z : Int) : Ball :=
  (Nat.sub (Nat.add bias z.toNat) (-z).toNat, 0,
    Nat.ble (-z).toNat (Nat.add bias z.toNat))
def sumBalls (n : Nat) (f : Nat → Ball) : Ball :=
  Nat.rec (motive := fun _ => Ball) zero (fun i a => add a (f i)) n
/-- A fixed number of Newton iterations proposes an integer square root.
fsqrt verifies both enclosing inequalities independently of how t was chosen. -/
def rootGuess (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (Nat.shiftLeft scale 1)
    (fun _ x => Nat.shiftRight (Nat.add x (Nat.div n x)) 1) 14
def rsqrt (x : Ball) : Ball :=
  finv p bias (fsqrt p bias x (rootGuess (Nat.shiftLeft (Nat.sub x.1 bias) p)))

def rad (n : Nat) := Nat.add 1 (Nat.div scale (Nat.pow 10 n))

end
end T30.Shape.DigitBase
