module
meta import T30Reader
public import T30.Twin.RelayRun

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace T30.Twin.Search.Packed.Relay
noncomputable section

def children (t : Tables30) (b : Size30) (d : Data30) (path steps : Nat) :=
  packedFolds (recoverSide t (start30 d) b.levels) path steps

-- No face prices needed when every fold slot is a child job.
def branchCheck (t : Tables30) (b : Size30) (d : Data30) (path steps count : Nat) :=
  let u := children t b d path steps
  Star.billEnd t b d (tw_levels30 t d b.levels) ||| (u.bad ||| (u.active ^^^ mask30 (32*count)))

variable {t : Tables30} {Ω : Family} {b : Size30} {d : Data30} {path steps count : Nat}

theorem branch (atlas : Atlas t Ω)
    (prices : ∀ T v, Ω T v → Proper T t v → Star.Rotation T ∧ Star.PriceOK t T b d)
    (header : ReadyHeader d.root)
    (ok : branchCheck t b d path steps count=0) (root : Models t Ω (rawRow d.root)) :
    ∃ k, k<count ∧ Models t Ω (payload (children t b d path steps) k) := by
  obtain ⟨star,other⟩ := Nat.or_eq_zero_iff.mp ok
  obtain ⟨clean,active⟩ := Nat.or_eq_zero_iff.mp other
  have live : Live (root30 d.root).active 0 := by
    intro j hj
    change (2^32-1 : Nat).testBit (32*0+j) = true
    rw [Nat.testBit_two_pow_sub_one,Nat.mul_zero,Nat.zero_add]
    exact decide_eq_true hj
  rw [←singleRow] at root
  apply Classical.byContradiction
  intro no
  apply deny (s:=start30 d) atlas prices star Star.base (baseTidy header) _
    ⟨cleanRoot _,0,live,root⟩
  intro p item good
  let r := recoverSide t (start30 d) b.levels
  obtain ⟨k,l,h⟩ := follow (s:=r) item (foldTracks r path steps) clean
  exact no ⟨k,inMask (n:=count) active l,h ▸ good⟩

end
end T30.Twin.Search.Packed.Relay
