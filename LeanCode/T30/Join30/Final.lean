module
public import T30.Join30.Close
public import T30.Scan30.Live
public import T30.BoxWhole
public import T30.AllBills8

/-!
# Thirty points

`T30.thomson30`: the full statement for thirty points on the sphere, without hypotheses.
-/

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace T30
open T30.Assembly.Production
theorem thomson30 : Thomson30.Statement :=
  Join30.close Closing.hulls whole allBills8
end T30
end
