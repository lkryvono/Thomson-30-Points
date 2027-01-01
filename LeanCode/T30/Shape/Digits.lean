module
public import T30.Shape.DigitKernel
public import T30.Signed30.OrbitValues

/-!
# The numbers of the theorem to 100 decimals

`T30.Shape.Digit.numbers`: the fourteen numbers of the minimizer have the decimals `digits`.
`T30.Shape.Digit.energy`: its energy has the decimals `energyDigits`.

The map `Signed30.Orbit.T` contracts distances near the minimizer by the factor `1 / 2`, and the
minimizer is its fixed point. At the point `center` this map moves every coordinate by at most
`10 ^ (-115) / 2`, because the forces there are at most `10 ^ (-118)`. So the minimizer has a
distance of at most `10 ^ (-115)` from `center`.
-/

@[expose] public section
set_option autoImplicit false
namespace T30.Shape.Digit
open CAP.Interval Finset Thomson30 DigitBase
open Signed30.Orbit (A I K sample code neg)
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 600

theorem checked_force : forceTest = true := by decide +kernel
theorem checked_energy : energyTest = true := by decide +kernel

abbrev Has := FEnc p bias

theorem all_spec {n : ℕ} {f : ℕ → Bool} (h : allN n f = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (allN n f && f n) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hl,hr⟩ := h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · exact hr
    · exact ih hl e

theorem allF_spec {n : ℕ} [NeZero n] {f : Fin n → Bool} (h : allF f = true)
    (i : Fin n) : f i = true := by
  have he : Fin.ofNat n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [he] using all_spec h i.isLt

theorem sumN_cast (n : ℕ) (f : ℕ → ℕ) :
    (sumN n f : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    change ((sumN n f + f n : ℕ) : ℝ) = _
    rw [Nat.cast_add,ih,Fin.sum_univ_castSucc]
    rfl

theorem zero_has : Has zero 0 := by
  intro _
  simp [zero,Enc]

theorem one_has : Has one 1 := by
  intro _
  simp [one,Enc,scale,Nat.one_shiftLeft]

theorem sum_has (n : ℕ) {f : ℕ → Ball} {v : Fin n → ℝ}
    (h : ∀ i : Fin n, Has (f i.val) (v i)) : Has (sumBalls n f) (∑ i, v i) := by
  induction n with
  | zero => rw [Fin.sum_univ_zero]; exact zero_has
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact fadd_sound (ih (v := fun i => v i.castSucc) (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumF_has {n : ℕ} [NeZero n] {f : Fin n → Ball} {v : Fin n → ℝ}
    (h : ∀ i, Has (f i) (v i)) : Has (sumF f) (∑ i, v i) := by
  apply sum_has
  intro i
  rw [show Fin.ofNat n i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  exact h i

theorem scale_eq : (scale : ℝ) = 2^p := by simp [scale,Nat.one_shiftLeft]

theorem mag_cast (x y : ℕ) : (magnitude x y : ℝ) = |(x : ℝ) - y| := by
  change ((x - y + (y - x) : ℕ) : ℝ) = _
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem mag_bound {b : Ball} {v : ℝ} (h : Has b v) (ok : b.2.2 = true) :
    |v| ≤ (mag b : ℝ)/2^p := by
  rw [le_div_iff₀ (by positivity),← abs_of_pos (by positivity : (0:ℝ) < 2^p),←abs_mul]
  change _ ≤ ((magnitude b.1 bias + b.2.1 : ℕ) : ℝ)
  rw [Nat.cast_add,mag_cast]
  have e := (abs_add_le ((b.1 : ℝ) - bias) (v * 2^p - ((b.1 : ℝ) - bias))).trans
    (add_le_add le_rfl (h ok))
  rwa [add_sub_cancel] at e

theorem int_eq (z : ℤ) (ok : (intBall z).2.2 = true) :
    ((intBall z).1 : ℝ) - bias = z := by
  change Nat.ble (-z).toNat (bias + z.toNat) = true at ok
  change ((bias + z.toNat - (-z).toNat : ℕ) : ℝ) - bias = z
  rw [Nat.cast_sub (Nat.le_of_ble_eq_true ok),Nat.cast_add]
  cases z <;> simp

theorem int_has (z : ℤ) : Has (intBall z) (z / (2^p : ℝ)) := by
  intro ok
  unfold Enc
  rw [int_eq _ ok,div_mul_cancel₀ _ (by positivity),sub_self,abs_zero]
  exact Nat.cast_nonneg _

theorem rsqrt_has {b : Ball} {v : ℝ} (h : Has b v) : Has (rsqrt b) (Real.sqrt v)⁻¹ :=
  finv_sound (fsqrt_sound h)

theorem rsqrt_pos {b : Ball} {v : ℝ} (h : Has b v) (ok : (rsqrt b).2.2 = true) : 0 < v :=
  fsqrt_pos h ((withFlag_ok ok).2)

def center (a : A) : ℝ := centerInt a / (2^p : ℝ)
def Near (r : ℝ) (d : Parameters) := ∀ a, |d a - center a| ≤ r

theorem box_has {r : ℕ} {d : Parameters} (hd : Near ((r:ℝ) / 2^p) d) (a : A) :
    Has (box r a) (d a) := by
  intro ok
  change |d a * 2^p - ((intBall (centerInt a)).1 - (bias:ℝ))| ≤ r
  rw [int_eq _ ok]
  have h := (le_div_iff₀ (by positivity : (0:ℝ)<2^p)).mp (hd a)
  rwa [← abs_of_pos (by positivity : (0:ℝ)<2^p),← abs_mul,
    sub_mul,center,div_mul_cancel₀ _ (by positivity)] at h

variable {r : ℕ} {d : Parameters}
abbrev Fits (r : ℕ) (d : Parameters) := Near ((r:ℝ)/2^p) d

theorem u_has (hd : Fits r d) (i : I) (k : K) : Has (u r i k) (raw d i k) := by
  have hp : Has (select r (code i k)) (Signed30.Orbit.R.pick d (code i k)) := by
    rw [select,Signed30.Orbit.R.pick]
    by_cases h : code i k < 14
    · rw [dif_pos h,dif_pos h]
      exact box_has hd _
    rw [dif_neg h,dif_neg h]
    split
    · exact one_has
    · exact zero_has
  
  rw [Signed30.Orbit.R.raw_apply,u]
  split
  · simpa only [zero_sub] using! fsub_sound zero_has hp
  · exact hp

theorem ip_has {a b : K → Ball} {v w : K → ℝ} (ha : ∀ k, Has (a k) (v k))
    (hb : ∀ k, Has (b k) (w k)) : Has (ip a b) (Signed30.Orbit.R.ip v w) :=
  sumF_has fun k => fmul_sound (ha k) (hb k)

theorem len_has (hd : Fits r d) (i : I) : Has (len r i) ‖raw d i‖⁻¹ := by
  rw [← Signed30.Orbit.R.inv_norm]
  exact rsqrt_has (ip_has (u_has hd i) (u_has hd i))

theorem x_has (hd : Fits r d) (i : I) (k : K) : Has (x r i k) (X d i k) :=
  fmul_sound (len_has hd i) (u_has hd i k)

theorem q_has (hd : Fits r d) (i j : I) : Has (qv r i j) (Signed30.Orbit.R.q d i j) := by
  rw [Signed30.Orbit.R.q_eq]
  have e (k) : Has (dif (x r i) (x r j) k) (Signed30.Orbit.R.dif (X d i) (X d j) k) :=
    fsub_sound (x_has hd i k) (x_has hd j k)
  exact rsqrt_has (ip_has e e)

theorem cube_has {v : ℝ} {a : Ball} (h : Has a v) : Has (mul (mul a a) a) (v^3) := by
  rw [pow_succ,sq]
  exact fmul_sound (fmul_sound h h) h

theorem f_has (hd : Fits r d) (i j : I) (k : K) : Has (force r i j k) (Signed30.Orbit.R.f d i j k) :=
  fmul_sound (cube_has (q_has hd i j)) (fsub_sound (x_has hd j k)
    (fmul_sound (ip_has (x_has hd i) (x_has hd j)) (x_has hd i k)))

theorem center_fits : Fits 0 center := by
  intro a
  simp

theorem force0_has (a : A) : Has (force0 a) (Signed30.Orbit.R.F center a) := by
  simp only [force0,Signed30.Orbit.R.F,Signed30.Orbit.R.row]
  apply sumF_has
  intro j
  split
  · exact zero_has
  · exact f_has center_fits _ _ _

theorem force_small (a : A) : |Signed30.Orbit.R.F center a| ≤ 1 / 10 ^ 118 := by
  have e := allF_spec checked_force a
  rw [Bool.and_eq_true] at e
  apply (mag_bound (force0_has a) e.1).trans
  have h := Nat.le_of_ble_eq_true e.2
  have hh : (10:ℝ)^118 * mag (force0 a) ≤ scale := by
    exact_mod_cast (show 10^118 * mag (force0 a) ≤ scale from h)
  rw [scale_eq] at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact hh

theorem inverse_small : ∀ a k : A, (Signed30.Orbit.inverseInt a k).natAbs ≤ 30 * 2 ^ 177 := by
  decide +kernel

theorem B_small (a k : A) : |Signed30.Orbit.B a k| ≤ 30 := by
  have h : ((Signed30.Orbit.inverseInt a k).natAbs : ℝ) ≤ 30 * 2 ^ 177 := by
    exact_mod_cast inverse_small a k
  rw [Nat.cast_natAbs,Int.cast_abs] at h
  have e : Signed30.Orbit.B a k = Signed30.Orbit.inverseInt a k / (2:ℝ) ^ 177 := rfl
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2 ^ 177),div_le_iff₀ (by positivity)]
  exact h

theorem move_small : ‖center - Signed30.Orbit.T center‖ ≤ 1 / (2 * 10 ^ 115) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  have e : (center - Signed30.Orbit.T center) a =
      ∑ k, Signed30.Orbit.B a k * Signed30.Orbit.R.F center k := by
    simp only [Signed30.Orbit.T,Signed30.Orbit.product,Pi.sub_apply]
    ring
  rw [e,Real.norm_eq_abs]
  calc
    _ ≤ ∑ k, |Signed30.Orbit.B a k * Signed30.Orbit.R.F center k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : A, (30:ℝ) * (1 / 10 ^ 118) := sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (B_small a k) (force_small k) (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num

theorem center_near : Signed30.Orbit.Near Signed30.Orbit.bigR center := by
  have h : ∀ a : A, ((centerInt a - Signed30.Orbit.centerInt a * 2 ^ 263).natAbs * 10 ^ 8) ≤ 2 ^ 440 := by
    decide +kernel
  intro a
  have e : center a - Signed30.Orbit.center a =
      ((centerInt a - Signed30.Orbit.centerInt a * 2 ^ 263 : ℤ) : ℝ) / 2 ^ 440 := by
    have u : center a = centerInt a / (2:ℝ) ^ 440 := rfl
    have v : Signed30.Orbit.center a = Signed30.Orbit.centerInt a / (2:ℝ) ^ 177 := rfl
    rw [u,v]
    push_cast
    field_simp
    try ring
  have g : (((centerInt a - Signed30.Orbit.centerInt a * 2 ^ 263).natAbs : ℕ) : ℝ) * 10 ^ 8 ≤ 2 ^ 440 := by
    exact_mod_cast h a
  rw [Nat.cast_natAbs,Int.cast_abs] at g
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2 ^ 440),div_le_iff₀ (by positivity)]
  exact (fun (x y : ℝ) (h : x * 10 ^ 8 ≤ y) => (by linarith : x ≤ 1 / 100000000 * y)) _ _ g

/-- The distance of the minimizer from `center`. -/
theorem approach {d : Parameters} (hd : IsReference d) (a : A) : |d a - center a| ≤ 1 / 10 ^ 115 := by
  have c := Signed30.Orbit.contraction center_near (Signed30.Orbit.near_of_box hd.1)
  rw [Signed30.Orbit.root_fixed hd] at c
  have t := norm_sub_le_norm_sub_add_norm_sub center (Signed30.Orbit.T center) d
  have m := move_small
  have h : ‖center - d‖ ≤ 1 / 10 ^ 115 := by
    have e : (1:ℝ) / (2 * 10 ^ 115) = 1 / 10 ^ 115 / 2 := by ring
    rw [e] at m
    linarith
  rw [abs_sub_comm]
  exact (norm_le_pi_norm (center - d) a).trans h

/-- **The fourteen numbers of the minimizer to 100 decimals.** -/
theorem numbers {d : Parameters} (hd : IsReference d) (a : A) :
    (digits a : ℝ) / 10 ^ 100 < d a ∧ d a < (digits a : ℝ) / 10 ^ 100 + 1 / 10 ^ 100 := by
  have h : ∀ a : A, digits a * 10 ^ 15 * 2 ^ 440 + 2 ^ 440 < centerInt a * 10 ^ 115 ∧
      centerInt a * 10 ^ 115 + 2 ^ 440 < (digits a + 1) * 10 ^ 15 * 2 ^ 440 := by
    decide +kernel
  obtain ⟨lo,hi⟩ := h a
  have lo' : (digits a : ℝ) * 10 ^ 15 * 2 ^ 440 + 2 ^ 440 < centerInt a * 10 ^ 115 := by exact_mod_cast lo
  have hi' : (centerInt a : ℝ) * 10 ^ 115 + 2 ^ 440 < (digits a + 1) * 10 ^ 15 * 2 ^ 440 := by exact_mod_cast hi
  have u : center a = centerInt a / (2:ℝ) ^ 440 := rfl
  have l1 : (digits a : ℝ) / 10 ^ 100 + 1 / 10 ^ 115 < center a := by
    rw [u,lt_div_iff₀ (by positivity)]
    have e : ((digits a : ℝ) / 10 ^ 100 + 1 / 10 ^ 115) * 2 ^ 440 =
        ((digits a : ℝ) * 10 ^ 15 * 2 ^ 440 + 2 ^ 440) / 10 ^ 115 := by field_simp
    rw [e,div_lt_iff₀ (by positivity)]
    exact lo'
  have l2 : center a < (digits a : ℝ) / 10 ^ 100 + 1 / 10 ^ 100 - 1 / 10 ^ 115 := by
    rw [u,div_lt_iff₀ (by positivity)]
    have e : ((digits a : ℝ) / 10 ^ 100 + 1 / 10 ^ 100 - 1 / 10 ^ 115) * 2 ^ 440 =
        (((digits a : ℝ) + 1) * 10 ^ 15 * 2 ^ 440 - 2 ^ 440) / 10 ^ 115 := by field_simp
    rw [e,lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨x,y⟩ := abs_le.mp (approach hd a)
  constructor <;> linarith

theorem energy_has {d : Parameters} (hd : IsReference d) : Has energyB (E (X d)) := by
  have fit : Fits small d := by
    intro a
    apply (approach hd a).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have h : 2 ^ 440 ≤ small * 10 ^ 115 := by decide +kernel
    exact_mod_cast h
  simp only [E,Finset.sum_filter,one_div]
  unfold energyB
  apply sumF_has
  intro i
  apply sumF_has
  intro j
  split
  · exact q_has fit _ _
  · exact zero_has

/-- **The energy of the minimizer to 100 decimals.** -/
theorem energy {d : Parameters} (hd : IsReference d) :
    (energyDigits : ℝ) / 10 ^ 100 < E (X d) ∧ E (X d) < (energyDigits : ℝ) / 10 ^ 100 + 1 / 10 ^ 100 := by
  have t := checked_energy
  simp only [energyTest,Bool.and_eq_true] at t
  have lo : energyDigits * scale < (energyB.1-bias-energyB.2.1)*10^100 := Nat.blt_eq.mp t.1.2
  have hi : (energyB.1+energyB.2.1-bias)*10^100 < (energyDigits+1)*scale := Nat.blt_eq.mp t.2
  have hlo : 0 < energyB.1-bias-energyB.2.1 :=
    Nat.pos_of_ne_zero fun eq => by rw [eq,zero_mul] at lo; exact absurd lo (Nat.not_lt_zero _)
  have h1 : bias ≤ energyB.1 := by omega
  have h2 : energyB.2.1 ≤ energyB.1-bias := by omega
  have h3 : bias ≤ energyB.1+energyB.2.1 := by omega
  have low : (energyDigits:ℝ) * scale < ((energyB.1-bias-energyB.2.1:ℕ):ℝ)*10^100 := by exact_mod_cast lo
  have high : ((energyB.1+energyB.2.1-bias:ℕ):ℝ)*10^100 < ((energyDigits:ℝ)+1)*scale := by exact_mod_cast hi
  rw [scale_eq,Nat.cast_sub h2,Nat.cast_sub h1] at low
  rw [scale_eq,Nat.cast_sub h3,Nat.cast_add] at high
  have e := energy_has hd t.1.1
  unfold Enc at e
  rw [abs_le] at e
  have h : (0:ℝ) < 2^p := by positivity
  rw [← add_div]
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_right _ h.le
    linarith
  · rw [lt_div_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_right _ h.le
    linarith

end
end T30.Shape.Digit
end
