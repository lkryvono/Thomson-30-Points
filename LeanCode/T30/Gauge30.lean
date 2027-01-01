module
public import T30.FaceBook30
meta import T30Reader
@[expose] public section
set_option autoImplicit false
namespace T30.Gauge
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
-- The printed prices of the faces, as the searches use them.
readBook16 "Gauge30.bin"
/-- Upper estimate of the angle sum around a vertex for each of the six letters. -/
def Q (i : ℕ) : ℤ := [-71183448777, -72635537549, -73472513891, -74667355611, -75481047561, -76640525410].getD i 0
/-- What one face may cost at most. -/
def add : ℤ := -896983204
def corner (a : ℕ) := if a=6 then [2,3] else [a]
def options (x : ℕ) := if x=49 then [14,21] else
  (corner (x/7)).flatMap fun a => (corner (x%7)).map fun b => a*6+b
noncomputable def pos (a b c : ℕ) := 8436-(36-a)*(37-a)*(38-a)/6+
   ((36-a)*(37-a)-(36-b)*(37-b))/2+c-b
noncomputable def raw (i j k : ℕ) :=
  let a := min i (min j k)
  let c := max i (max j k)
  let b := i+j+k-a-c
  (Nat.land (Nat.shiftRight Common16Gauge30Raw (96*pos a b c)) (2^48-1):ℤ)
end
end T30.Gauge
