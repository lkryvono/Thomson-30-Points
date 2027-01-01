module
public import T30.TwoChecks
@[expose] public section
namespace T30.Two
def tab (n : Nat) (f : Nat → Int) : List Int := (List.range n).map f
end T30.Two
