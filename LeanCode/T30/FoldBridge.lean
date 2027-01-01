module
public import T30.Certificates.Segment.Segment30AJ0
public import T30.TiltFinish
public import T30.TiltClose
public import T30.Scheme30
public import T30.Gauge30Link
@[expose] public section
set_option autoImplicit false
open T30 T30.Axes T30.Lanes T30.Face T30.Face.P16 G16.ProdA
namespace X3
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def base : Axes.Source := ⟨Outer30Pfoldf.tab,⟨2400000000,by decide⟩,Segment30AJ0.data,Segment30AJ0.zone,fun _ _ => .one⟩
theorem addr : ∀ a b c : Fin 36, a.val ≤ b.val → b.val ≤ c.val →
    Gauge.pos a b c = indexOf 36 a b c := by decide +kernel
theorem rowEq (x a b c : ℕ) (ab : a≤b) (bc : b≤c) (hc : c<36) :
    (Nat.land (Nat.shiftRight x (96*Gauge.pos a b c)) (2^48-1):ℤ) =
       target true (readRow true x a b c) := by
  rw [addr ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,hc⟩ ab bc]
  simp only [target,bias,if_true,Nat.cast_zero,sub_zero,word,cut,readRow,row,CAP.slot,
     CAP.mask,Nat.shiftRight_zero]
  let z := Nat.shiftRight x (96*indexOf 36 a b c)
  change ((z &&& (2^48-1) : ℕ):ℤ) = ↑((z &&& (2^96-1)) % 2^48 : ℕ)
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (by decide)]
theorem rawEq (i j k : ℕ) (hi : i<36) (hj : j<36) (hk : k<36) :
    Gauge.raw i j k = prices true whole.stock.T i j k := by
  change _ = prices true Common16Tariff30AT i j k
  unfold Gauge.raw
  rw [gauge30Link]
  simp only [prices,T30.Face.P16.normalize]
  split_ifs
  · rw [show min i (min j k) = i by omega,show max i (max j k) = k by omega,show i+j+k-i-k=j by omega]
    exact rowEq _ _ _ _ (by omega) (by omega) (by omega)
  · rw [show min i (min j k) = i by omega,show max i (max j k) = j by omega,show i+j+k-i-j=k by omega]
    exact rowEq _ _ _ _ (by omega) (by omega) (by omega)
  · rw [show min i (min j k) = k by omega,show max i (max j k) = j by omega,show i+j+k-k-j=i by omega]
    exact rowEq _ _ _ _ (by omega) (by omega) (by omega)
  · rw [show min i (min j k) = j by omega,show max i (max j k) = k by omega,show i+j+k-j-k=i by omega]
    exact rowEq _ _ _ _ (by omega) (by omega) (by omega)
  · rw [show min i (min j k) = j by omega,show max i (max j k) = i by omega,show i+j+k-j-i=k by omega]
    exact rowEq _ _ _ _ (by omega) (by omega) (by omega)
  · rw [show min i (min j k) = k by omega,show max i (max j k) = i by omega,show i+j+k-k-i=j by omega]
    exact rowEq _ _ _ _ (by omega) (by omega) (by omega)
theorem wages : wage whole.stock.W = Fold30.sample.W := by
  funext i
  by_cases h : i<6
  · interval_cases i <;> decide +kernel
  have large : 6 ≤ i := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  have z : Nat.shiftRight Common16Tariff30AW (64*(6+j))=0 := by
    change Common16Tariff30AW >>> (64*(6+j)) = 0
    rw [Nat.mul_add,Nat.shiftRight_add,show Common16Tariff30AW >>> (64*6) = 0 by decide +kernel,Nat.zero_shiftRight]
  change ((Nat.land (Nat.shiftRight Common16Tariff30AW (64*(6+j))) _ - Speed.C:ℕ):ℤ) = _
  rw [z]
  simp [Fold30.sample,Fold30.scheme,List.getD,show ¬ 6+j<6 by omega]
theorem headOK :
  (base.health && base.outer.baseline (56*Gauge.add+3596039459040) &&
   every (fun i => decide (10000000000*Gauge.Q i ≤ -2*FP.πup*wage whole.stock.W i)) 6) = true := by decide +kernel
def Checks := G16.Red.Full G16.Red.fastLookup G16.Red.point whole ∧ whole.Certified Segment30AJ0.src
theorem fold (h : Checks) : ∃ p u, (Fold30.scheme p u).Valid := by
  have a := whole.stock.fold_valid base Gauge.add (Q:=Gauge.Q) ⟨headOK,G16.Red.done h.1 h.2⟩
  rw [wages] at a
  refine ⟨_,_,a.price,a.baseline,a.angles,a.transfer,?_⟩
  intro i j k hi hj hk
  have f := a.faces i j k hi hj hk
  dsimp only at f
  rw [← rawEq i j k hi hj hk] at f
  exact f
end
end X3
