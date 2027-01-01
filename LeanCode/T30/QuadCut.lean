module
public import T30.QuadRows
@[expose] public section
namespace T30.Quad
structure Work where
  d : Kind
  i : Role
  j : Role
  k : Role
  a : Box
  b : Box
  c : Box
  x : Axis
  y : Axis
  z : Axis
def work (d : Kind) (a b c : Band) : Work :=
  ⟨d,style qp.nu a d.i,style qp.nu b d.j,style qp.nu c d.k,
    a.x,b.x,c.x,d.i.axis a,d.j.axis b,d.k.axis c⟩
def Work.eval (w : Work) := check qp w.d w.i w.j w.k w.a w.b w.c w.x w.y w.z
def Work.paid (w : Work) := ∃ t, w.eval t = true
theorem Work.single {w : Work} {t : Tree} (h : w.eval t = true) : w.paid := ⟨t,h⟩
theorem from_paid {d : Kind} {a b c : Band} (h : (work d a b c).paid) :
    ∃ t, checkBand qp d a b c t = true := by
  obtain ⟨t,e⟩ := h
  refine ⟨t,?_⟩
  unfold checkBand
  exact Bool.or_eq_true_iff.mpr (Or.inr e)
def Axis.fork : Axis → Bool | .endPt _ => false | .split .. => true
def Axis.child (k : Bool) : Axis → Axis
  | .split _ l r => if k then r else l
  | .endPt a => .endPt a
theorem joint {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha,hb];rfl
def Work.r (w : Work) (u : Bool) : Work :=
  {w with a := if u then w.a.right else w.a.left, x := w.x.child u}
theorem Work.join_r {w : Work} (e : w.x.fork = true)
    (l : (w.r false).paid) (h : (w.r true).paid) : w.paid := by
  rcases w with ⟨d,i,j,k,a,b,c,x,y,z⟩
  cases x with
  | endPt => contradiction
  | split =>
    obtain ⟨t,p⟩ := l
    obtain ⟨u,q⟩ := h
    exact ⟨.r t u,joint p q⟩
def Work.u (w : Work) (u : Bool) : Work :=
  {w with b := if u then w.b.right else w.b.left, y := w.y.child u}
theorem Work.join_u {w : Work} (e : w.y.fork = true)
    (l : (w.u false).paid) (h : (w.u true).paid) : w.paid := by
  rcases w with ⟨d,i,j,k,a,b,c,x,y,z⟩
  cases y with
  | endPt => contradiction
  | split =>
    obtain ⟨t,p⟩ := l
    obtain ⟨u,q⟩ := h
    exact ⟨.u t u,joint p q⟩
def Work.v (w : Work) (u : Bool) : Work :=
  {w with c := if u then w.c.right else w.c.left, z := w.z.child u}
theorem Work.join_v {w : Work} (e : w.z.fork = true)
    (l : (w.v false).paid) (h : (w.v true).paid) : w.paid := by
  rcases w with ⟨d,i,j,k,a,b,c,x,y,z⟩
  cases z with
  | endPt => contradiction
  | split =>
    obtain ⟨t,p⟩ := l
    obtain ⟨u,q⟩ := h
    exact ⟨.v t u,joint p q⟩
end T30.Quad
