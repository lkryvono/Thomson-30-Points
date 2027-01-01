module
public import T30.Scan30.DoublePool
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000
open T30.Search T30.Twin.Search T30.Twin.Search.Packed T30.Twin.Search.Packed.Wild T30.Twin.Search.Packed.Relay
namespace T30.Twin.Search.Packed.Pilot.Batch
noncomputable section
/-- `selectHeader` with few operations on whole numbers. -/
def pick (n x i : Nat) :=
  Nat.lor (Nat.land x (2^1120-1))
  (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight x 1248) (2^32-1)) 1248)
  (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight x (Nat.add 1280 (Nat.mul 32 i))) (2^32-1)) 1120)
  (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight x (Nat.add 1280 (Nat.mul 32 (Nat.add n i)))) (2^32-1)) 1152)
  (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight x (Nat.add 1280 (Nat.mul 32 (Nat.add (Nat.mul 2 n) i)))) (2^32-1)) 1184)
   (Nat.shiftLeft (Nat.land (Nat.shiftRight x (Nat.add 1280 (Nat.mul 32 (Nat.add (Nat.mul 3 n) i)))) (2^32-1)) 1216)))))

theorem pickBit (n x i b : Nat) : (pick n x i).testBit b =
   ((x.testBit b && decide (b<1120)) || ((decide (1248≤b) && (x.testBit (1248+(b-1248)) && decide (b-1248<32))) ||
   ((decide (1120≤b) && (x.testBit (1280+32*i+(b-1120)) && decide (b-1120<32))) ||
   ((decide (1152≤b) && (x.testBit (1280+32*(n+i)+(b-1152)) && decide (b-1152<32))) ||
   ((decide (1184≤b) && (x.testBit (1280+32*(2*n+i)+(b-1184)) && decide (b-1184<32))) ||
    (decide (1216≤b) && (x.testBit (1280+32*(3*n+i)+(b-1216)) && decide (b-1216<32)))))))) := by
  unfold pick
  change ((x &&& (2^1120-1)) ||| ((((x >>> 1248) &&& (2^32-1)) <<< 1248) ||| ((((x >>> (1280+32*i)) &&& (2^32-1)) <<< 1120) |||
    ((((x >>> (1280+32*(n+i))) &&& (2^32-1)) <<< 1152) ||| ((((x >>> (1280+32*(2*n+i))) &&& (2^32-1)) <<< 1184) |||
    (((x >>> (1280+32*(3*n+i))) &&& (2^32-1)) <<< 1216)))))).testBit b = _
  simp only [Nat.testBit_or]
  change ((x &&& (2^1120-1)).testBit b || ((((x >>> 1248) &&& (2^32-1)) <<< 1248).testBit b || ((((x >>> (1280+32*i)) &&& (2^32-1)) <<< 1120).testBit b ||
    ((((x >>> (1280+32*(n+i))) &&& (2^32-1)) <<< 1152).testBit b || ((((x >>> (1280+32*(2*n+i))) &&& (2^32-1)) <<< 1184).testBit b ||
    (((x >>> (1280+32*(3*n+i))) &&& (2^32-1)) <<< 1216).testBit b))))) = _
  simp only [Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,ge_iff_le]

theorem pickSame (n x i : Nat) : selectHeader n x i = pick n x i := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [pickBit]
  by_cases h : b<1280
  · have e : b = 32*(b/32)+b%32 := by omega
    have hj : b%32<32 := by omega
    generalize b/32 = c at *
    generalize b%32 = j at *
    subst e
    have hc : c<40 := by omega
    rw [selectHeader,collectRead _ _ _ _ hc hj]
    by_cases a : c<35
    · rw [if_neg (by omega),Nat.testBit_shiftRight,decide_eq_true (by omega : 32*c+j<1120),decide_eq_false (by omega : ¬1248≤32*c+j),
        decide_eq_false (by omega : ¬1120≤32*c+j),decide_eq_false (by omega : ¬1152≤32*c+j),decide_eq_false (by omega : ¬1184≤32*c+j),
        decide_eq_false (by omega : ¬1216≤32*c+j)]
      simp
    · have q : c=35 ∨ c=36 ∨ c=37 ∨ c=38 ∨ c=39 := by omega
      rcases q with rfl|rfl|rfl|rfl|rfl
      · rw [if_pos (by omega),Nat.testBit_shiftRight,decide_eq_false (by omega : ¬32*35+j<1120),decide_eq_false (by omega : ¬1248≤32*35+j),
          decide_eq_true (by omega : 1120≤32*35+j),decide_eq_false (by omega : ¬1152≤32*35+j),decide_eq_false (by omega : ¬1184≤32*35+j),
          decide_eq_false (by omega : ¬1216≤32*35+j),decide_eq_true (by omega : 32*35+j-1120<32),
          show 1280+(32*n*(35-35)+32*i)+j = 1280+32*i+(32*35+j-1120) by omega]
        simp
      · rw [if_pos (by omega),Nat.testBit_shiftRight,decide_eq_false (by omega : ¬32*36+j<1120),decide_eq_false (by omega : ¬1248≤32*36+j),
          decide_eq_true (by omega : 1120≤32*36+j),decide_eq_true (by omega : 1152≤32*36+j),decide_eq_false (by omega : ¬1184≤32*36+j),
          decide_eq_false (by omega : ¬1216≤32*36+j),decide_eq_false (by omega : ¬32*36+j-1120<32),decide_eq_true (by omega : 32*36+j-1152<32),
          show 1280+(32*n*(36-35)+32*i)+j = 1280+32*(n+i)+(32*36+j-1152) by omega]
        simp
      · rw [if_pos (by omega),Nat.testBit_shiftRight,decide_eq_false (by omega : ¬32*37+j<1120),decide_eq_false (by omega : ¬1248≤32*37+j),
          decide_eq_false (by omega : ¬32*37+j-1120<32),decide_eq_false (by omega : ¬32*37+j-1152<32),
          decide_eq_true (by omega : 1184≤32*37+j),decide_eq_false (by omega : ¬1216≤32*37+j),decide_eq_true (by omega : 32*37+j-1184<32),
          show 1280+(32*n*(37-35)+32*i)+j = 1280+32*(2*n+i)+(32*37+j-1184) by omega]
        simp
      · rw [if_pos (by omega),Nat.testBit_shiftRight,decide_eq_false (by omega : ¬32*38+j<1120),decide_eq_false (by omega : ¬1248≤32*38+j),
          decide_eq_false (by omega : ¬32*38+j-1120<32),decide_eq_false (by omega : ¬32*38+j-1152<32),decide_eq_false (by omega : ¬32*38+j-1184<32),
          decide_eq_true (by omega : 1216≤32*38+j),decide_eq_true (by omega : 32*38+j-1216<32),
          show 1280+(32*n*(38-35)+32*i)+j = 1280+32*(3*n+i)+(32*38+j-1216) by omega]
        simp
      · rw [if_neg (by omega),Nat.testBit_shiftRight,decide_eq_false (by omega : ¬32*39+j<1120),decide_eq_true (by omega : 1248≤32*39+j),
          decide_eq_false (by omega : ¬32*39+j-1120<32),decide_eq_false (by omega : ¬32*39+j-1152<32),decide_eq_false (by omega : ¬32*39+j-1184<32),
          decide_eq_false (by omega : ¬32*39+j-1216<32),decide_eq_true (by omega : 32*39+j-1248<32),
          show 1248+(32*39+j-1248) = 32*39+j by omega]
        simp
  · rw [selectHeader,collectHigh _ _ _ (by omega),decide_eq_false (by omega : ¬b<1120),decide_eq_false (by omega : ¬b-1248<32),
      decide_eq_false (by omega : ¬b-1120<32),decide_eq_false (by omega : ¬b-1152<32),decide_eq_false (by omega : ¬b-1184<32),
      decide_eq_false (by omega : ¬b-1216<32)]
    simp
end
end T30.Twin.Search.Packed.Pilot.Batch
end
