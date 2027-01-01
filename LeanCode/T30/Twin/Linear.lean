module
meta import T30Reader
public import T30.Twin.Trial

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 1500000
abbrev30 "Linear.bin"
namespace T30.Twin.Search.Packed
noncomputable section
def exposeBy (n f : Nat → Nat) (a b c wh other qa qb ta tb : Nat) :=
  let lt := cut qa ta &&& wh
  let rt := cut tb qb &&& wh
  let tri := f (n (lt ^^^ rt))
  let ad := f (n (c &&& lt))
  let bd := f (n (c &&& rt))
  let single := cut wh ((a &&& f ad) ||| (b &&& f bd)) ||| c
  other ||| (single &&& f tri)

def nzM (w m x : Nat) := (((x+Words.guard w-ones30 w) &&& Words.guard w) >>> 31)*m
def flipM (w m x : Nat) := ones30 w*m ^^^ x
theorem nzEq (w : Nat) : nzM w 4294967295 = nz w := by kernel_rfl
theorem flipEq (w : Nat) : flipM w 4294967295 = flip w := by kernel_rfl
theorem generalOpen (t : Tables30) (s : State30) (w b x l c : Nat) (p : Move30)
    (A B C wh other qa qb ta tb m : Nat) :
    tw_linearopened t s (args w b x l c) p A B C wh other qa qb ta tb m =
    exposeBy (nzM w m) (flipM w m) A B C wh other qa qb ta tb := by kernel_rfl
end
end T30.Twin.Search.Packed
