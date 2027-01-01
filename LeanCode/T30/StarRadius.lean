module
meta import T30Reader
public import T30.StarMask

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 130000
set_option maxRecDepth 1500
namespace T30.Search.Packed.Star
noncomputable section
variable (t : Tables30) (s : State30) (w r f g v h u : Nat)
theorem priceAt :
    (rootBill t s ⟨w,ones30 w,r,f,g,v⟩ ⟨h,0⟩ u).key=(instanceOf t s w r f g v h).query u := by
  rw [liftRoot,param,converted]
theorem generalKey (x : Star30) (o : x.one=ones30 x.width) :
    (rootBill t s x ⟨h,0⟩ u).key=(Job.mk t s x h).query u := by
  cases x with
  | mk w z r f g v =>
    change z=ones30 w at o
    subst z
    exact priceAt t s w r f g v h u
theorem priceKey (b : Size30) (d : Data30) :
    (rootBill t (spreadStars s b) (billInputs b d) ⟨s.active,0⟩ u).key =
      (input t b d s).query u :=
  generalKey t (spreadStars s b) s.active u (billInputs b d) rfl

def payment (t : Tables30) (b : Size30) (d : Data30) (run : Run30) :=
  let p := grouped run b d
  rootBill t (spreadStars p b) (billInputs b d) ⟨p.active,0⟩ (radius t)

theorem highRoot (b : Size30) (d : Data30) (run : Run30)
    (pf : Profile t) (hi : 0<t.d8 ∨ 0<t.d7) : payment t b d run = price30 t b d run := by
  have sm := pf.single
  have e : radius t = Nat.add (Nat.mul t.d8 256) 255 := by
    rcases (show t.d8=0 ∨ t.d8=1 by omega) with z|z
    · simp [radius,rootDegree,z,show t.d7>0 by omega]
    · simp [radius,rootDegree,z]
  unfold payment
  rw [e,old]
  rfl
end
end T30.Search.Packed.Star
