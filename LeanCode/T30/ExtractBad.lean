module
meta import T30Reader
public import T30.Match

@[expose] public section
theorem pullL30 {u v : Nat} (h : Nat.lor u v = 0) : u=0 := (Nat.or_eq_zero_iff.mp h).1
theorem pullR30 {u v : Nat} (h : Nat.lor u v = 0) : v=0 := (Nat.or_eq_zero_iff.mp h).2
