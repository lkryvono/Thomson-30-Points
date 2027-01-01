module
public meta import Lean.Elab.Command
public meta import T30Reader
public import T30.LazyEq
public import T30.FaceSum9
public meta section
/-! Commands that write the records, the rails and the faces of one box without elaborating each statement.
They only propose declarations; the kernel checks every one of them. -/
set_option Elab.async false
open Lean Elab Command Term Meta
namespace Node10
/-- little-endian number of n bytes from i on, eight bytes at a time -/
partial def natFast (a : ByteArray) (i n : Nat) : Nat :=
  if n > 128 then
    let m := (n / 16) * 8
    natFast a i m ||| (natFast a (i+m) (n-m) <<< (8*m))
  else Id.run do
    let r := n % 8
    let q := n / 8
    let mut v := 0
    for k in [0:r] do v := (v <<< 8) ||| a[i+n-k-1]!.toNat
    for k in [0:q] do v := (v <<< 64) ||| (a.extract (i+8*(q-k-1)) (i+8*(q-k))).toUInt64LE!.toNat
    return v
def recName (env : Environment) (e l b : Nat) := mkPrivateName env (`Node10 ++ .mkSimple s!"r{e}_{l}_{b}")
def recTree (env : Environment) (e l b : Nat) : Expr :=
  let n := recName env e l b
  if env.contains n then mkConst n else mkConst ``Tree1.nil
/-- the records of a box: edge, level, block, length, word -/
elab "loadRec12 " s:str : command => do
  let a ← dataFile s
  let mut p := 0
  while p < a.size do
    if p+16 > a.size then throwError "short record header"
    let j := natFast a p 4
    let l := natFast a (p+4) 4
    let b := natFast a (p+8) 4
    let n := natFast a (p+12) 4
    if p+16+n > a.size then throwError "short record word"
    let v := mkRawNatLit (natFast a (p+16) n)
    p := p+16+n
    let env ← getEnv
    let tree := mkApp3 (mkConst ``Tree1.node) v (recTree env j (l+1) (2*b)) (recTree env j (l+1) (2*b+1))
    liftCoreM <| addDecl <| .defnDecl {name := recName env j l b, levelParams := [], type := mkConst ``Tree1, value := tree, hints := .regular 1, safety := .safe}
def rows12 (s : String) : Array (Array String) :=
  ((s.splitOn ";").map fun r => ((r.splitOn " ").filter (· ≠ "")).toArray).toArray
def num12 (s : String) : TermElabM Expr :=
  match s.toNat? with
  | some n => return mkNatLit n
  | none => throwError "not a number: {s}"
def tpl (s : TermElabM Term) : TermElabM Expr := do
  let e ← elabTerm (← s) none
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e
def leafName (s : String) : CoreM Name := return mkPrivateName (← getEnv) (`Leaf ++ .mkSimple s)
def addThm (n : Name) (t v : Expr) : CoreM Unit :=
  addDecl <| .thmDecl {name := n, levelParams := [], type := t, value := v}
/-- rails `n s t first last`, the check of the records and the bounds of the edges: r_i, c_i, p_i -/
elab "rails12 " d:ident rw:ident un:ident lg:ident s:str : command => liftTermElabM do
  let T ← tpl `(fun r : T30.Node.Red.Rail => T30.Node.Red.railCheck $d $rw $un r = true)
  let V ← tpl `(fun (r : T30.Node.Red.Rail) (h : T30.Node.Red.railCheckL $d $rw $un r = true) => T30.Node.Red.rail_lazy h)
  let PT ← tpl `(fun r : T30.Node.Red.Rail => T30.Node.Red.Paid $d $rw r)
  let PV ← tpl `(fun (r : T30.Node.Red.Rail) (h : T30.Node.Red.railCheck $d $rw $un r = true) => T30.Node.Red.rail_ok $lg h)
  let R ← tpl `(fun (n s t a b : ℕ) (u v w : Tree1) => (⟨n,s,t,fun i => bif Nat.beq i 0 then u else bif Nat.beq i 1 then v else w,⟨a,b⟩⟩ : T30.Node.Red.Rail))
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  for (r,i) in (rows12 s.getString).zipIdx do
    unless r.size = 5 do throwError "rail {i}"
    let env ← getEnv
    let v ← r.mapM num12
    let n ← leafName s!"r{i}"
    addDecl <| .defnDecl {name := n, levelParams := [], type := mkConst ``T30.Node.Red.Rail, hints := .regular 1, safety := .safe, value := R.beta (v ++ #[recTree env i 0 0,recTree env i 0 1,recTree env i 0 2])}
    let c ← leafName s!"c{i}"
    addThm c (T.beta #[mkConst n]) (V.beta #[mkConst n,yes])
    addThm (← leafName s!"p{i}") (PT.beta #[mkConst n]) (PV.beta #[mkConst n,mkConst c])
def int12 (s : String) : TermElabM Expr :=
  match s.toInt? with
  | some n => return toExpr n
  | none => throwError "not a number: {s}"
def bool12 (s : String) : Expr := if s = "1" then mkConst ``Bool.true else mkConst ``Bool.false
/-- faces `f hm goal long target tips` and three times `edge turned shift`: w_i, face9_i and the sum of all faces, faces9 -/
elab "faces12 " d:ident rw:ident gp:ident g:ident s:str : command => liftTermElabM do
  let W ← tpl `(fun (f hm goal : ℕ) (long : Bool) (tgt : ℤ) (tips : ℕ → T30.Node.Red.Tip $d) (x y z : T30.Node.Red.Edge) =>
    T30.Node.Red.walkBeta $d $g f hm goal long tgt tips x y z = true)
  let V ← tpl `(fun (f hm goal : ℕ) (long : Bool) (tgt : ℤ) (tips : ℕ → T30.Node.Red.Tip $d) (x y z : T30.Node.Red.Edge)
    (h : T30.Node.Red.walkBetaL $d $g f hm goal long tgt tips x y z = true) => T30.Node.Red.walk_lazy h)
  let FT ← tpl `(fun (f : ℕ) (tgt : ℤ) => T30.Node.FaceBound $d f tgt)
  let FV ← tpl `(fun (f hm goal : ℕ) (long : Bool) (tgt : ℤ) (tips : ℕ → T30.Node.Red.Tip $d) (x y z : T30.Node.Red.Edge)
    (px : T30.Node.Red.Paid $d $rw x.r) (py : T30.Node.Red.Paid $d $rw y.r) (pz : T30.Node.Red.Paid $d $rw z.r)
    (h : T30.Node.Red.walkBeta $d $g f hm goal long tgt tips x y z = true) => T30.Node.Red.walkBeta_ok $gp px py pz h)
  let ty ← tpl `(ℕ → T30.Node.Red.Tip $d)
  let D ← tpl `($d)
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let mut sum := toExpr (0 : Int)
  let mut all := mkApp (mkConst ``T30.Node.begin9) D
  let R := rows12 s.getString
  for (r,i) in R.zipIdx do
    unless r.size = 15 do throwError "face {i}"
    let edge (k : Nat) : TermElabM Expr := do
      return mkApp3 (mkConst ``T30.Node.Red.Edge.mk) (mkConst (← leafName s!"r{r[k]!}")) (bool12 r[k+1]!) (← num12 r[k+2]!)
    let paid (k : Nat) : CoreM Expr := return mkConst (← leafName s!"p{r[k]!}")
    let tips ← elabTermEnsuringType (mkIdent (.mkSimple r[5]!)) ty
    let tgt ← int12 r[4]!
    let a := #[← num12 r[0]!,← num12 r[1]!,← num12 r[2]!,bool12 r[3]!,tgt,tips,← edge 6,← edge 9,← edge 12]
    let w ← leafName s!"w{i}"
    addThm w (W.beta a) (V.beta (a.push yes))
    let n ← leafName s!"face9_{i}"
    addThm n (FT.beta #[a[0]!,tgt]) (FV.beta (a ++ #[← paid 6,← paid 9,← paid 12,mkConst w]))
    all := mkAppN (mkConst ``T30.Node.push9) #[D,mkNatLit i,sum,tgt,all,mkConst n]
    sum ← mkAppM ``HAdd.hAdd #[sum,tgt]
  addThm (← leafName "faces9") (mkApp3 (mkConst ``T30.Node.Prefix9) D (mkNatLit R.size) sum) all
end Node10
