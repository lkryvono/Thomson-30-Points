module
meta import T30Reader
public import T30.Twin.Quota

public import T30.Twin.Entry
@[expose] public section
open T30.Search
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T30.Twin.Search.Packed

structure Valid (d : Edit) (i : Nat) (t : Tables30) (v : View) (T : Target) : Prop where
  prof : Profile t
  occ : Occupied v
  valid : Encoded t (payload d.s i) v
  real : Real T v
  hi : i<d.w
  small : revs d.w d.s 31 = 0

namespace Valid
variable {d : Edit} {i j g : Nat} {t : Tables30} {v : View} {T : Target}
variable (z : Valid d i t v T)
include z

theorem unknown (hj : j<v.n) : bit (d.missing t) i j = true ↔ v.lab j = 0 := by
  have j31 := Nat.lt_of_lt_of_le hj z.real.size
  have j32 : j<32 := by omega
  rw [Edit.missing,cutBit,atUsed z.valid z.hi j31,and_iff_right hj,Bool.eq_false_iff,Ne,
      Edit.known,aggBit (by decide)]
  constructor
  · intro hn
    by_cases q : v.lab j=0
    · exact q
    obtain ⟨hl,hu⟩ := T.degrees _ j31
    rw [← z.real.exactLab hj q] at hl hu
    refine False.elim (hn ⟨v.lab j-4,by omega,?_⟩)
    exact (atLabel z.valid j32 (by omega) (by omega)).mpr (by omega)
  · rintro lab ⟨k,hk,h⟩
    · have a := (atLabel z.valid j32 (show 4≤k+4 by omega) (by omega)).mp h
      omega
theorem capAt (hj : j<v.n) (lo : 4≤g) (hg : g≤8) :
    bit (d.cap t g) i j = true ↔ v.cap j = g := by
  have j31 := Nat.lt_of_lt_of_le hj z.real.size
  have j32 : j<32 := by omega
  have raw : bit d.s.cap6 i j = true ↔ test (payload d.s i .cap6) j :=
    ⟨fun h => ⟨j32,h⟩,fun ⟨_,h⟩ => h⟩
  have info := z.valid.residual j hj
  have lab := z.valid.known j
  have labBit := atLabel (d:=d) z.valid j32 lo hg
  have status := z.unknown hj
  have q : g=4 ∨ g=5 ∨ g=6 ∨ g=7 ∨ g=8 := by omega
  by_cases h : v.lab j = 0
  · rcases info h with ⟨f,e⟩|⟨f,e⟩
    · rcases q with rfl|rfl|rfl|rfl|rfl <;>
        simp only [Edit.cap,orBit,andBit,cutBit,Bool.eq_false_iff,Ne,raw,labBit,status,h,e,f] <;> simp
    · rcases q with rfl|rfl|rfl|rfl|rfl <;>
        simp only [Edit.cap,orBit,andBit,cutBit,Bool.eq_false_iff,Ne,raw,labBit,status,h,e,f] <;> simp
  · rcases q with rfl|rfl|rfl|rfl|rfl <;>
      simp only [Edit.cap,orBit,andBit,cutBit,labBit,status,lab h,h,false_and,or_false]

theorem capRange (hj : j<v.n) : 4 ≤ v.cap j ∧ v.cap j ≤ 8 := by
  by_cases q : v.lab j=0
  · rcases z.valid.residual _ hj q with ⟨_,h⟩|⟨_,h⟩
    · omega
    · omega
  have := z.valid.known j q
  have := z.real.exactLab hj q
  have := T.degrees j (Nat.lt_of_lt_of_le hj z.real.size)
  omega

theorem atFull (hj : j<v.n) :
    bit (d.full t) i j = true ↔ v.cap j ≤ v.drawn j := by
  have j31 := Nat.lt_of_lt_of_le hj z.real.size
  obtain ⟨lo,hi⟩ := z.capRange hj
  rw [Edit.full,aggBit (by decide)]
  constructor
  · rintro ⟨k,hk,b⟩
    rw [andBit,z.capAt hj (by omega) (by omega),Edit.D,
          thresholdExact z.real z.valid z.hi hj (by omega) (by omega)] at b
    omega
  · intro e
    refine ⟨v.cap j - 4,by omega,?_⟩
    rw [andBit,z.capAt hj (by omega) (by omega),Edit.D,
        thresholdExact z.real z.valid z.hi hj (by omega) (by omega)]
    omega

theorem notTight (hj : j<v.n) (h : v.drawn j + 2 ≤ v.cap j) :
    bit (d.tight t) i j = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne,Edit.tight,aggBit (by decide)]
  have hi := (z.capRange hj).2
  rintro ⟨k,hk,b⟩
  · rw [andBit,z.capAt hj (by omega) (by omega),Edit.D,
        thresholdExact z.real z.valid z.hi hj (by omega) (by omega)] at b
    omega
end Valid
end T30.Twin.Search.Packed
