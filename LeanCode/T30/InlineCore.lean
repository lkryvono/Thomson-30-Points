module
meta import T30Reader
public import T30.Defs

@[expose] public section
theorem inline30 (f : Nat → Nat → State30) (z : State30) (a b m : Nat) (p : z=f a m) (q : a=b) :
    z=f b m := q ▸ p
