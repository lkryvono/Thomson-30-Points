module
public import T30.SwiftReal
public import T30.Rated

/-! The tests of `Swift` give the bounds `Rated`. -/
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace Cert.Swift
open T30.One T30.One.Lane T30.One.Lane.Fix T30.Face T30.Node
noncomputable section

theorem l0_eq (r : ℕ) : l0 r = lane r 0 := rfl
theorem l1_eq (r : ℕ) : l1 r = lane r 1 := rfl
theorem l2_eq (r : ℕ) : l2 r = lane r 2 := rfl
theorem l3_eq (r : ℕ) : l3 r = lane r 3 := rfl
theorem l4_eq (r : ℕ) : l4 r = lane r 4 := rfl
theorem l5_eq (r : ℕ) : l5 r = lane r 5 := rfl

theorem two_low (v w i : ℕ) : ((v >>> (w*i)) &&& (2^(w+w)-1)) &&& (2^w-1) = atN v w i := by
  rw [fetch,Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_add_left w w))]
  try rw [pow_mul]
theorem two_high (v w i : ℕ) : ((v >>> (w*i)) &&& (2^(w+w)-1)) >>> w = atN v w (i+1) := by
  rw [fetch,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,pow_add 2 w w,
    Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,← pow_add]
  rw [show w*i+w = w*(i+1) by ring,pow_mul]
theorem a40_eq (v i : ℕ) : a40 (two40 v i) = at40 v i := two_low v 40 i
theorem b40_eq (v i : ℕ) : b40 (two40 v i) = at40 v (i+1) := two_high v 40 i
theorem a48_eq (v i : ℕ) : a48 (two48 v i) = atN v 48 i := two_low v 48 i
theorem b48_eq (v i : ℕ) : b48 (two48 v i) = atN v 48 (i+1) := two_high v 48 i

theorem mask_bits : every (fun l => every (fun j => Nat.testBit mask015 (768*l+j) && Nat.testBit mask015 (768*l+(64+j)) &&
    Nat.testBit mask015 (768*l+(320+j)) && Nat.testBit mask2 (768*l+(128+j)) && Nat.testBit mask3 (768*l+(192+j))) 64) 32 = true := by
  decide +kernel
theorem lane_bit (r l i j : ℕ) (hi : i < 12) :
    (lane (atN r 768 l) i).testBit j = (decide (j<64) && r.testBit (768*l+(64*i+j))) := by
  change (get 64 (get 768 r l) i).testBit j = _
  rw [get_bit,get_bit]
  by_cases h : j<64
  · simp [h,show 64*i+j<768 by omega]
  simp [h]
theorem turned_ok {r s l : ℕ} (h : turned r s = true) (hl : l < 32) : Opp6 (atN r 768 l) (atN s 768 l) := by
  simp only [turned,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  have M := fun j (hj : j<64) => forall_ok (forall_ok mask_bits l hl) j hj
  simp only [Bool.and_eq_true] at M
  have same (i : ℕ) (hi : i<12) (m : ∀ j, j<64 → Nat.testBit mask015 (768*l+(64*i+j)) = true) :
      lane (atN r 768 l) i = lane (atN s 768 l) i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [lane_bit _ _ _ _ hi,lane_bit _ _ _ _ hi]
    by_cases hj : j<64
    · have z := congrArg (fun z => Nat.testBit z (768*l+(64*i+j))) a
      change (r &&& mask015).testBit _ = (s &&& mask015).testBit _ at z
      rw [Nat.testBit_and,Nat.testBit_and,m j hj,Bool.and_true,Bool.and_true] at z
      rw [z]
    simp [hj]
  have q0 := same 0 (by decide) (fun j hj => by simpa using (M j hj).1.1.1.1)
  have q1 := same 1 (by decide) (fun j hj => (M j hj).1.1.1.2)
  refine ⟨?_,same 5 (by decide) (fun j hj => (M j hj).1.1.2),?_,?_⟩
  · apply Nat.eq_of_testBit_eq
    intro j
    change (get 128 _ 0).testBit j = (get 128 _ 0).testBit j
    rw [get_bit,get_bit]
    by_cases hj : j<128
    · by_cases h64 : j<64
      · have z := congrArg (fun z => Nat.testBit z j) q0
        change (get 64 _ 0).testBit j = (get 64 _ 0).testBit j at z
        rw [get_bit,get_bit] at z
        simpa [h64,hj] using z
      have z := congrArg (fun z => Nat.testBit z (j-64)) q1
      change (get 64 _ 1).testBit _ = (get 64 _ 1).testBit _ at z
      rw [get_bit,get_bit,show 64*1+(j-64) = j by omega] at z
      simpa [show j-64<64 by omega,hj] using z
    simp [hj]
  · apply Nat.eq_of_testBit_eq
    intro j
    rw [lane_bit _ _ _ _ (by decide),lane_bit _ _ _ _ (by decide)]
    by_cases hj : j<64
    · have z := congrArg (fun z => Nat.testBit z (768*l+(192+j))) c
      change ((r &&& mask2) <<< 64).testBit _ = (s &&& mask3).testBit _ at z
      rw [Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_and,(M j hj).2,
        show 768*l+(192+j)-64 = 768*l+(128+j) by omega,(M j hj).1.2] at z
      simpa [hj,show 64 ≤ 768*l+(192+j) by omega] using z
    simp [hj]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [lane_bit _ _ _ _ (by decide),lane_bit _ _ _ _ (by decide)]
  by_cases hj : j<64
  · have z := congrArg (fun z => Nat.testBit z (768*l+(192+j))) b
    change (r &&& mask3).testBit _ = ((s &&& mask2) <<< 64).testBit _ at z
    rw [Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_and,(M j hj).2,
      show 768*l+(192+j)-64 = 768*l+(128+j) by omega,(M j hj).1.2] at z
    simpa [hj,show 64 ≤ 768*l+(192+j) by omega] using z
  simp [hj]

/-- Linear functions between two knots. -/
def place (d : Data) (k : ℕ) (s : ℝ) : ℝ := 2*(s*scale-at40 d.kn k)/((at40 d.kn (k+1):ℝ)-at40 d.kn k)-1
theorem arc_line {d : Data} {k : ℕ} {s : ℝ} (lt : at40 d.kn k < at40 d.kn (k+1)) (f : ℕ → ℕ) {a b : ℝ}
    (ha : (f k:ℝ) = big+a) (hb : (f (k+1):ℝ) = big+b) :
    (arc d k f).v s = ((a+b)/2+place d k s*(b-a)/2)/scale ∧
    (arc d k f).d s = (b-a)/((at40 d.kn (k+1):ℝ)-at40 d.kn k) := by
  have p := (sub_pos.mpr (Nat.cast_lt (α:=ℝ) |>.mpr lt)).ne'
  have q := scale_pos.ne'
  constructor
  · simp only [arc,ext,rise,val,measuredP,place,ha,hb]
    field_simp
    ring
  simp only [arc,ext,rise,ha,hb]
  ring
theorem place_in {d : Data} {k : ℕ} {s : ℝ} (w : SpanK d k) (v : s ∈ Set.Icc (knot d k) (endVal d k)) :
    -1 ≤ place d k s ∧ place d k s ≤ 1 ∧ 
    s*scale = at40 d.kn k + (1+place d k s)/2*((at40 d.kn (k+1):ℝ)-at40 d.kn k) := by
  have lt : at40 d.kn k < at40 d.kn (k+1) := by have := w.width; have := w.trim; omega
  have p := sub_pos.mpr (Nat.cast_lt (α:=ℝ) |>.mpr lt)
  have a : (at40 d.kn k:ℝ) ≤ s*scale := (div_le_iff₀ scale_pos).mp v.1
  have b : s*scale ≤ (at40 d.kn (k+1):ℝ) := ((le_div_iff₀ scale_pos).mp v.2).trans (Nat.cast_le.mpr w.trim)
  unfold place
  refine ⟨?_,?_,by field_simp; ring⟩
  · rw [le_sub_iff_add_le,neg_add_cancel]
    exact div_nonneg (by linarith) p.le
  rw [sub_le_iff_le_add,div_le_iff₀ p]
  linarith

theorem near_ofI {tab i j : ℕ} {x : ℝ} {m : ℕ} (h : E (fromTab tab i) x m) :
    ((at56 tab i:ℝ)-U ≤ scale*x) ∧ scale*x ≤ (at56 tab (i+1):ℝ)-U := by
  obtain ⟨⟨l,h⟩,_⟩ := h
  have b : U ≤ big := by decide +kernel
  change val (big+at56 tab i-U) ≤ x at l
  change x ≤ val (big+at56 tab (i+1)-U) at h
  rw [val_del b,div_le_iff₀ scale_pos] at l
  rw [val_del b,le_div_iff₀ scale_pos] at h
  constructor <;> linarith
theorem signs_ok {g : ℕ} (h : signs g = true) :
    U ≤ at56 (g >>> 80) 0 ∧ at56 (g >>> 80) 3 ≤ U ∧ U ≤ at56 (g >>> 80) 4 ∧ U ≤ at56 (g >>> 80) 6 ∧
    U ≤ at56 (g >>> 80) 8 ∧ U ≤ at56 (g >>> 80) 10 := by
  simp only [signs,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  exact ⟨a,b,c,d,e,f⟩
theorem near_ri {g : ℕ} {s : ℝ} (z : DenData (g >>> 80) s) (h : signs g = true) :
    Near (scale*riJet.v s) (scale*(-riJet.d s)) (scale*riJet.dd s) (pl g 0) (pl g 1) (mi g 3) (mi g 2) (pl g 4) (pl g 5) := by
  obtain ⟨h0,h3,h4,_⟩ := signs_ok h
  have a := near_ofI (j:=0) z.ri.x
  have b := near_ofI (j:=0) z.ri.v
  have c := near_ofI (j:=0) z.ri.k
  constructor
  · exact (Nat.cast_sub h0).trans_le a.1
  · exact a.2.trans (up_sub _ _)
  · refine (Nat.cast_sub h3).trans_le ?_
    have := b.2
    change _ ≤ (at56 (g >>> 80) 3:ℝ)-U at this
    linarith
  · refine le_trans ?_ (up_sub _ _)
    have := b.1
    change (at56 (g >>> 80) 2:ℝ)-U ≤ _ at this
    rw [mul_neg]
    change _ ≤ (U:ℝ)-(at56 (g >>> 80) 2:ℝ)
    linarith
  · exact (Nat.cast_sub h4).trans_le c.1
  · exact c.2.trans (up_sub _ _)
theorem near_den {g : ℕ} {s : ℝ} (z : DenData (g >>> 80) s) (h : signs g = true) :
    Near (scale*denJet.v s) (scale*denJet.d s) (scale*denJet.dd s) (pl g 6) (pl g 7) (pl g 8) (pl g 9) (pl g 10) (pl g 11) := by
  obtain ⟨_,_,_,h6,h8,h10⟩ := signs_ok h
  have a := near_ofI (j:=0) z.den.x
  have b := near_ofI (j:=0) z.den.v
  have c := near_ofI (j:=0) z.den.k
  exact ⟨(Nat.cast_sub h6).trans_le a.1,a.2.trans (up_sub _ _),(Nat.cast_sub h8).trans_le b.1,b.2.trans (up_sub _ _),
    (Nat.cast_sub h10).trans_le c.1,c.2.trans (up_sub _ _)⟩

structure Panel (D g : ℕ) : Prop where
  den : fine D (pl g 6) (pl g 9) (pl g 8) (pl g 11) = true
  ri : fine D (pl g 0) (mi g 2) (mi g 3) (pl g 5) = true
  both : fine D (s0l g) (s1h g) (s1l g) (s2h g) = true
  one : pl g 1*pl g 9 ≤ mi g 3*pl g 6
  two : 2*(mi g 2*pl g 9) ≤ pl g 4*pl g 6+pl g 0*pl g 10
theorem panel_ok {D g : ℕ} (h : panel D g = true) : Panel D g := by
  simp only [panel,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
  exact ⟨a,b,c,d,e⟩
theorem near_mul {D g : ℕ} {R0 R1 R2 D0 D1 D2 : ℝ} (p : Panel D g)
    (r : Near R0 R1 R2 (pl g 0) (pl g 1) (mi g 3) (mi g 2) (pl g 4) (pl g 5))
    (d : Near D0 D1 D2 (pl g 6) (pl g 7) (pl g 8) (pl g 9) (pl g 10) (pl g 11)) :
    Near (R0*D0) (R1*D0-R0*D1) (R2*D0+R0*D2-2*(R1*D1)) (s0l g) (s0h g) (s1l g) (s1h g) (s2l g) (s2h g) := by
  have n (i : ℕ) : (0:ℝ) ≤ pl g i := Nat.cast_nonneg _
  have m (i : ℕ) : (0:ℝ) ≤ mi g i := Nat.cast_nonneg _
  have r0 := (n 0).trans r.l0
  have r1 := (m 3).trans r.l1
  have r2 := (n 4).trans r.l2
  have d0 := (n 6).trans d.l0
  have d1 := (n 8).trans d.l1
  have d2 := (n 10).trans d.l2
  constructor
  · simp only [s0l,Nat.mul_eq,Nat.cast_mul]
    exact mul_le_mul r.l0 d.l0 (n 6) r0
  · simp only [s0h,Nat.mul_eq,Nat.cast_mul]
    exact mul_le_mul r.h0 d.h0 d0 (n 1)
  · simp only [s1l,Nat.mul_eq,Nat.sub_eq,Nat.cast_sub p.one,Nat.cast_mul]
    linarith [mul_le_mul r.l1 d.l0 (n 6) r1,mul_le_mul r.h0 d.h1 d1 (n 1)]
  · simp only [s1h,Nat.mul_eq,Nat.sub_eq]
    refine le_trans ?_ (up_sub _ _)
    simp only [Nat.cast_mul]
    linarith [mul_le_mul r.h1 d.h0 d0 (m 2),mul_le_mul r.l0 d.l1 (n 8) r0]
  · simp only [s2l,Nat.mul_eq,Nat.sub_eq,Nat.add_eq,Nat.cast_sub p.two,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    linarith [mul_le_mul r.l2 d.l0 (n 6) r2,mul_le_mul r.l0 d.l2 (n 10) r0,mul_le_mul r.h1 d.h1 d1 (m 2)]
  · simp only [s2h,Nat.mul_eq,Nat.sub_eq,Nat.add_eq]
    refine le_trans ?_ (up_sub _ _)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    linarith [mul_le_mul r.h2 d.h0 d0 (n 5),mul_le_mul r.h0 d.h2 d2 (n 1),mul_le_mul r.l1 d.l1 (n 8) r1]

/-- The first knot, the last test and the reading of the stored values for one edge. -/
structure Read (d : Data) (k e : ℕ) (m0 m1 x0 x1 y0 y1 z0 z1 : ℕ) : Prop where
  m0 : m0 = at40 d.m (e*d.k+k)
  m1 : m1 = at40 d.m (e*d.k+(k+1))
  x0 : x0 = atN d.sb 48 ((e*3+0)*d.k+k)
  x1 : x1 = atN d.sb 48 ((e*3+0)*d.k+(k+1))
  y0 : y0 = atN d.sb 48 ((e*3+1)*d.k+k)
  y1 : y1 = atN d.sb 48 ((e*3+1)*d.k+(k+1))
  z0 : z0 = atN d.sb 48 ((e*3+2)*d.k+k)
  z1 : z1 = atN d.sb 48 ((e*3+2)*d.k+(k+1))
theorem read_ok (d : Data) (k e : ℕ) : Read d k e
    (a40 (two40 d.m (d.k*e+k))) (b40 (two40 d.m (d.k*e+k)))
    (a48 (two48 d.sb (3*(d.k*e)+k))) (b48 (two48 d.sb (3*(d.k*e)+k)))
    (a48 (two48 d.sb (d.k+(3*(d.k*e)+k)))) (b48 (two48 d.sb (d.k+(3*(d.k*e)+k))))
    (a48 (two48 d.sb (2*d.k+(3*(d.k*e)+k)))) (b48 (two48 d.sb (2*d.k+(3*(d.k*e)+k)))) := by
  constructor <;> simp only [a40_eq,b40_eq,a48_eq,b48_eq] <;> congr 1 <;> ring

variable {d : Data} {k e : ℕ} {s : ℝ} {m0 m1 x0 x1 y0 y1 z0 z1 : ℕ}
theorem rawW_nat (z n j : ℕ) : (rawW d z n j:ℝ) = big+(at40 z (n*d.k+j):ℝ) := by
  unfold rawW;push_cast;rfl
theorem rawT_nat (n i j : ℕ) : (rawT d n i j:ℝ) = big+((atN d.sb 48 ((n*3+i)*d.k+j):ℝ)-off40) := by
  have b : (1099511627776:ℕ) ≤ big := by decide +kernel
  unfold rawT
  rw [Nat.cast_sub (b.trans (Nat.le_add_right _ _)),Nat.cast_add]
  change _ = _+(_-((1099511627776:ℕ):ℝ))
  ring

/-- Values and slopes of the four linear functions. -/
structure Vals (d : Data) (k e : ℕ) (s : ℝ) (m0 m1 x0 x1 y0 y1 z0 z1 : ℕ) : Prop where
  m : (arc d k (rawW d d.m e)).v s = (((m0:ℝ)+m1)/2+place d k s*((m1:ℝ)-m0)/2)/scale
  m' : (arc d k (rawW d d.m e)).d s = ((m1:ℝ)-m0)/((at40 d.kn (k+1):ℝ)-at40 d.kn k)
  x : (arc d k (rawT d e 0)).v s = ((((x0:ℝ)-off40)+(x1-off40))/2+place d k s*((x1:ℝ)-x0)/2)/scale
  x' : (arc d k (rawT d e 0)).d s = ((x1:ℝ)-x0)/((at40 d.kn (k+1):ℝ)-at40 d.kn k)
  y : (arc d k (rawT d e 1)).v s = ((((y0:ℝ)-off40)+(y1-off40))/2+place d k s*((y1:ℝ)-y0)/2)/scale
  y' : (arc d k (rawT d e 1)).d s = ((y1:ℝ)-y0)/((at40 d.kn (k+1):ℝ)-at40 d.kn k)
  z : (arc d k (rawT d e 2)).v s = ((((z0:ℝ)-off40)+(z1-off40))/2+place d k s*((z1:ℝ)-z0)/2)/scale
  z' : (arc d k (rawT d e 2)).d s = ((z1:ℝ)-z0)/((at40 d.kn (k+1):ℝ)-at40 d.kn k)
theorem vals (lt : at40 d.kn k < at40 d.kn (k+1)) (r : Read d k e m0 m1 x0 x1 y0 y1 z0 z1) (s : ℝ) :
    Vals d k e s m0 m1 x0 x1 y0 y1 z0 z1 := by
  have M := arc_line (s:=s) lt (rawW d d.m e) (rawW_nat _ _ _) (rawW_nat _ _ _)
  have X := arc_line (s:=s) lt (rawT d e 0) (rawT_nat _ _ _) (rawT_nat _ _ _)
  have Y := arc_line (s:=s) lt (rawT d e 1) (rawT_nat _ _ _) (rawT_nat _ _ _)
  have Z := arc_line (s:=s) lt (rawT d e 2) (rawT_nat _ _ _) (rawT_nat _ _ _)
  rw [← r.m0,← r.m1] at M
  rw [← r.x0,← r.x1] at X
  rw [← r.y0,← r.y1] at Y
  rw [← r.z0,← r.z1] at Z
  exact ⟨M.1,M.2,X.1.trans (by ring),X.2.trans (by ring),Y.1.trans (by ring),Y.2.trans (by ring),
    Z.1.trans (by ring),Z.2.trans (by ring)⟩

/-- The second derivative of a product of two linear functions and `g`. -/
def bend (m x : Jet) (g0 g1 g2 : ℝ) (s : ℝ) := 2*m.d s*x.d s*g0+2*(m.d s*x.v s+m.v s*x.d s)*g1+m.v s*x.v s*g2
theorem arc_dd (d : Data) (l : ℕ) (f : ℕ → ℕ) (s : ℝ) : (arc d l f).dd s = 0 := rfl

theorem body_dd {B w m A x y z : Jet} (hm : m.dd s = 0) (hA : A.dd s = 0) (hx : x.dd s = 0) (hy : y.dd s = 0) (hz : z.dd s = 0) :
    (body false B w m A x y z).a.dd s = 2*bend m x (denJet.v s) (denJet.d s) (denJet.dd s) s-2*bend m y (riJet.v s) (riJet.d s) (riJet.dd s) s ∧
    (body false B w m A x y z).b.dd s = 2*bend m x (denJet.v s) (denJet.d s) (denJet.dd s) s+2*bend m y (riJet.v s) (riJet.d s) (riJet.dd s) s ∧
    (body false B w m A x y z).z.dd s = 4*bend m z (riJet.v s*denJet.v s) (riJet.d s*denJet.v s+riJet.v s*denJet.d s)
      (riJet.dd s*denJet.v s+riJet.v s*denJet.dd s+2*(riJet.d s*denJet.d s)) s ∧
    (body false B w m A x y z).C.dd s = -(2*m.d s*(x.d s*x.v s+y.d s*y.v s+z.d s*z.v s)+m.v s*((x.d s)^2+(y.d s)^2+(z.d s)^2)) := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [body,flipJ,twiceJ,bend,Bool.cond_false,Jet.mul,Jet.add,Jet.scale,Jet.constant,hm,hA,hx,hy,hz] <;> ring
end
end Cert.Swift
