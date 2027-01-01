module
public import T30.Certificates.Segment.Segment30BJ0
public import T30.TiltFinish
public import T30.BindWindow
public import T30.Certificates.Labeledge.Labeledge1
import all T30.Certificates.Labeledge.Labeledge1
import all T30.Tariff30B
@[expose] public section
open T30 T30.Axes T30.Labels T30.Labels.Bind G16.ProdB
namespace X3.B
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def base : Axes.Source := ⟨Outer30Pedge.tab,⟨2400000000,by decide⟩,Segment30BJ0.data,Segment30BJ0.zone,fun x y => (if value x ≤ 9102343750 ∧ 9105187500 ≤ value y ∧ 2843750 < value y-value x then (if value x ≤ 9355437500 ∧ 9358281250 ≤ value y ∧ 2843750 < value y-value x then (.two 9102343750 .one (.two 9105187500 .one (.two 9355437500 .one (.two 9358281250 .one .one)))) else (.two 9102343750 .one (.two 9105187500 .one .one))) else (if value x ≤ 9355437500 ∧ 9358281250 ≤ value y ∧ 2843750 < value y-value x then (.two 9355437500 .one (.two 9358281250 .one .one)) else .one))⟩
theorem headOK : (base.health && base.outer.baseline (edge1.base+3596039460000) &&
   base.limits edge1.B .one .one) = true := by decide +kernel
theorem wageEq (i : ℕ) (h : i < 8) : edge1.W i = Axes.wage whole.stock.W i := by
  interval_cases i <;> decide +kernel
def test := part edge1Block whole.stock.T
theorem pilot : test 6 = true := by decide +kernel
def Checks := G16.Red.Full G16.Red.fastLookup G16.Red.point whole ∧ whole.Certified Segment30BJ0.src ∧
  Bind.every test 72 = true
theorem prices (h : Checks) : ∃ q T, TableOK edge1 q T := by
  have a := whole.stock.table_ok base edge1.B edge1.base (l:=.one) (u:=.one)
    ⟨headOK,G16.Red.done h.1 h.2.1⟩
  exact ⟨_,_,Bind.transfer (b:=edge1Block) rfl wageEq (check_of_part h.2.2) a⟩
end
end X3.B
