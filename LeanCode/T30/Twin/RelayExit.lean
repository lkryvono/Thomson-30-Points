module
meta import T30Reader
public import T30.Twin.OptUnlock
public import T30.Twin.RelayRun

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T30.Twin.Search.Packed.Relay
open Wild
noncomputable section

variable {p : Packet} {T : Target} {v : View} {row : Row} {i j k n : Nat} {f : Nat → Nat}
    {m : Method} {t : Tables30} {Ω : Family} {a : Advice} {s : Run30} {out : Nat → Nat}

theorem carried (ok : payExcept m t a s out=0) (h : Proper T t v) (e : Encoded t row v)
    (seenRow : Item row s.archive) (prices : obligation t a T) :
    ∃ k, ExitAt m a out k ∧ Live (Wild.moved a s).active k ∧ row=payload (Wild.moved a s) k := by
  have zero : (Wild.moved a s).bad=0 := leftZero (leftZero (leftZero ok))
  have active : Nat.xor (Wild.moved a s).active (mask30 (Nat.mul 32 a.cuts))=0 :=
    rightZero (leftZero (leftZero ok))
  have width : a.cuts≤pieces m a*span m a := Nat.le_of_sub_eq_zero (rightZero (leftZero ok))
  obtain ⟨k,live,rows⟩ := follow (s:=s) seenRow (foldTracks s a.route a.stages) zero
  have eq : agreesAt row (Wild.moved a s) k := rows.symm ▸ atSource (Wild.moved a s) k
  have cut := inMask active live
  have lt := Nat.lt_of_lt_of_le cut width
  let w := span m a
  let j := k/w
  let i := k%w
  have pos : 0<w := Nat.two_pow_pos _
  have jlt : j<pieces m a := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have eqk : j*w+i=k := by dsimp only [j,i];rw [Nat.mul_comm];exact Nat.div_add_mod _ _
  let p := tile m t a s j
  have check : oneExcept m t a s out j=0 := seenNone (rightZero ok) jlt
  have roweq : p.slice=a.rows := xorMatch (rightZero (leftZero check))
  have sizeeq : p.size=a.size := xorMatch (leftZero (leftZero check))
  have read : Draw p i T v row := ⟨Nat.mod_lt k pos,shiftReadAt eqk eq,h,e⟩
  have due : TableOK p.t T p.cost p.slice p.size := by rw [roweq,sizeeq];exact prices
  have useful := rightZero check
  have valid : p.fault=0 := leftZero (leftZero useful)
  have full : p.active=(p.done (m.find p)).filled := xorMatch (leftZero (rightZero useful))
  have mask : p.finish (p.done (m.find p))=out j := xorMatch (rightZero (rightZero useful))
  have mark := outstanding read (shiftActiveAt eqk live) due (m.valid p) (Wild.checked valid)
    (rightZero (leftZero useful)) full
  rw [mask] at mark
  exact ⟨k,⟨cut,mark⟩,live,rows⟩

def relayCheck (m : Method) (t : Tables30) (b : Size30) (d : Data30) (a : Advice)
    (out : Nat → Nat) (s : Run30) :=
  Star.billEnd t b d (runFrom t s b.levels) ||| payExcept m t a (recoverSide t s b.levels) out

def Returned (m : Method) (t : Tables30) (Ω : Family) (b : Size30) (a : Advice)
    (out : Nat → Nat) (s : Run30) :=
  ∀ k, ExitAt m a out k →
    ¬Models t Ω (payload (Wild.moved a (recoverSide t s b.levels)) k)

variable {b : Size30} {d : Data30}

theorem close (atlas : Atlas t Ω)
    (prices : ∀ T v, Ω T v → Proper T t v → Star.Rotation T ∧ Star.PriceOK t T b d)
    (faces : ∀ T v, Ω T v → Proper T t v → obligation t a T)
    (start : Star.Strip s.archive) (tidy : Tidy s.frontier)
    (ok : relayCheck m t b d a out s=0)
    (link : Returned m t Ω b a out s) : ¬Subsumes (Models t Ω) s.frontier := by
  apply deny (s:=s) (b:=b) (d:=d) atlas prices (leftZero ok) start tidy
  rintro p it ⟨T,v,h,g,e,x⟩
  obtain ⟨k,exit,_,rfl⟩ := carried (m:=m) (out:=out) (s:=recoverSide t s b.levels)
    (rightZero ok) g e it (faces _ _ h g)
  exact link k exit ⟨T,v,h,g,e,x⟩

theorem searchParent (atlas : Atlas t Ω)
    (prices : ∀ T v, Ω T v → Proper T t v → Star.Rotation T ∧ Star.PriceOK t T b d)
    (faces : ∀ T v, Ω T v → Proper T t v → obligation t a T)
    (header : ReadyHeader d.root)
    (ok : relayCheck m t b d a out (start30 d)=0)
    (link : Returned m t Ω b a out (start30 d)) : ¬Models t Ω (rawRow d.root) := by
  intro root
  have live : Live (root30 d.root).active 0 := by
    intro j hj
    change (2^32-1 : Nat).testBit (32*0+j) = true
    rw [Nat.testBit_two_pow_sub_one,Nat.mul_zero,Nat.zero_add]
    exact decide_eq_true hj
  rw [←singleRow] at root
  exact close (s:=start30 d) (m:=m) (out:=out) atlas prices faces Star.base (baseTidy header) ok link
    ⟨cleanRoot _,0,live,root⟩

theorem forestParent (atlas : Atlas t Ω)
    (prices : ∀ T v, Ω T v → Proper T t v → Star.Rotation T ∧ Star.PriceOK t T b d)
    (faces : ∀ T v, Ω T v → Proper T t v → obligation t a T)
    (header : ReadyHeader d.root)
    (ok : relayCheck m t b d a out (fanStart n d)=0)
    (link : Returned m t Ω b a out (fanStart n d)) (hi : i<n) :
    ¬Models t Ω (fanRow n d.root i) := by
  intro root
  have live : Live (fan30 n d.root).active i := fun _ h => activeFanBits hi h
  rw [←fanPayload hi] at root
  exact close (s:=fanStart n d) (m:=m) (out:=out) atlas prices faces Star.base (fanTidy n header) ok link
    ⟨fanClean n _,i,live,root⟩

end
end T30.Twin.Search.Packed.Relay
