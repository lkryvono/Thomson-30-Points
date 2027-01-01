module
meta import T30Reader
public import T30.Twin.StarPlace

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T30.Twin.Search.Packed.Star
noncomputable section

variable {a : Job} {k i j g c x l z w n m : Nat} {T : Target} {v : View} {row : Row}

theorem shiftAt (hi : i<w) (safe : ∀ j, j<w → lane x j*2^n<4294967296) :
    lane (x <<< n) i = lane x i*2^n :=
  (congrArg (fun y => lane y i) (Nat.shiftLeft_eq x n)).trans
    (laneTimes (fun _ q => safe _ (Nat.lt_of_le_of_lt q hi)))

theorem shiftFits (hx : FitsWord w x) (safe : ∀ j, j<w → lane x j*2^n<4294967296) :
    FitsWord w (x <<< n) := by
  rw [Nat.shiftLeft_eq]
  exact fitMul hx safe

theorem singleAv (a : Job) (j g : Nat) (hi : i<a.w) :
    lane (a.avail j g) i≤1 := by
  rw [Job.avail,Job.o,laneAnd,laneOne hi]
  exact Nat.and_le_right

theorem highAvailabilityBound (a : Job) (hi : i<a.w) : lane a.high i ≤ 1 := by
  rw [Job.high,laneOr]
  exact Nat.lt_succ_iff.mp (Nat.or_lt_two_pow (n:=1)
    (Nat.lt_succ_of_le (singleAv a 3 a.t.d7 hi)) (Nat.lt_succ_of_le (singleAv a 4 a.t.d8 hi)))

theorem raiseAv (a : Job) (j : Nat) (hj : j<a.w) :
    lane (a.high) j * 2^1 <4294967296 := by
  have := highAvailabilityBound a hj
  omega
theorem avAt (a : Job) (hi : i<a.w) : lane a.av i =
    lane (a.avail 0 a.t.d4) i ||| lane (a.high) i * 2 := by
  rw [Job.av,laneOr,shiftAt hi (raiseAv a)]

theorem avLT (a : Job) (hi : i<a.w) : lane a.av i<4 := by
  rw [avAt _ hi]
  apply Nat.or_lt_two_pow (n:=2)
  · have := singleAv a 0 a.t.d4 hi;omega
  · have := highAvailabilityBound a hi;omega

theorem avFits (a : Job) : FitsWord a.w a.av :=
  fitOr (fitRight _ (fitOne _)) (shiftFits (fitOr (fitRight _ (fitOne _)) (fitRight _ (fitOne _))) (raiseAv a))

theorem raiseAv2 (a : Job) (j : Nat) (hj : j<a.w) : lane a.av j*2^2 <4294967296 := by
  have := avLT a hj
  omega
theorem raiseWord (C : Checked a) (j : Nat) (hj : j<a.w) : lane (a.word 8) j*2^8 <4294967296 := by
  have := C.wordSafe hj (by decide : 8≤8)
  omega
theorem raiseLevel (C : Checked a) (m j : Nat) (hj : j<a.w) :
    lane (a.level m) j*2^4 <4294967296 := by
  have := levelLT C hj m
  omega

theorem queryWidth (C : Sound a) (m : Nat) : FitsWord a.w (a.query m) :=
  fitOr (fitOr (fitOr (shiftFits (C.wordFits (by decide)) (raiseWord C.toChecked))
    (shiftFits (avFits a) (raiseAv2 a))) (shiftFits (levelFits C.toChecked m)
      (raiseLevel C.toChecked m))) (confirm C .lane)

theorem queryAt (C : Checked a) (m : Nat) (hi : i<a.w) :
    lane (a.query m) i =
      lane (a.word 8) i * 256 ||| lane a.av i * 4 ||| lane (a.level m) i * 16 ||| lane a.s.lane i := by
  rw [Job.query,laneOr,laneOr,laneOr,shiftAt hi (raiseWord C),shiftAt hi (raiseAv2 _),
    shiftAt hi (raiseLevel C _)]

namespace Reads
variable (p : Reads a i T v row)
include p

theorem availEq (hg : g<5) : lane (a.avail g (classCount a.t (g+4))) i=1 ↔ v.free (g+4) := by
  have bd := p.ok.prof.bound (g+4)
  have f : FitsWord a.w (ones30 a.w*classCount a.t (g+4)) :=
    repeatSmall _ (by omega)
  rw [Job.avail,Job.o,Nat.mul_comm (classCount _ _),bitOne _ p.width,
    testOver p.width (by decide) f (repLow _ (by omega)) (countSmall _ _),
    laneRepeat p.width (by omega),←p.belong hg]
  simp

theorem highOne (f : v.free 7 ∨ v.free 8) : lane a.high i=1 := by
  rw [Job.high,laneOr]
  rcases f with f|f
  · have h := (p.availEq (by decide : 3<5)).mpr f
    change lane (a.avail 3 a.t.d7) i=1 at h
    rw [h]
    have := singleAv a 4 a.t.d8 p.width
    rcases (show lane (a.avail 4 a.t.d8) i=0 ∨ lane (a.avail 4 a.t.d8) i=1 by omega) with e|e <;> rw [e] <;> decide
  · have h := (p.availEq (by decide : 4<5)).mpr f
    change lane (a.avail 4 a.t.d8) i=1 at h
    rw [h]
    have := singleAv a 3 a.t.d7 p.width
    rcases (show lane (a.avail 3 a.t.d7) i=0 ∨ lane (a.avail 3 a.t.d7) i=1 by omega) with e|e <;> rw [e] <;> decide
end Reads
end
end T30.Twin.Search.Packed.Star
