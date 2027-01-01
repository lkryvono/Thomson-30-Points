module
public import T30.Swift
public import T30.JetAudit

/-! Real bounds behind the tests of `Swift`: products of two linear functions and a function whose
derivatives lie between given bounds. -/
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace Cert.Swift
noncomputable section

theorem diff_parts (x y : ℕ) : ((x-y:ℕ):ℝ) - ((y-x:ℕ):ℝ) = (x:ℝ)-y := by
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h,Nat.cast_zero];ring
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h,Nat.cast_zero];ring
theorem up_sub (x y : ℕ) : (x:ℝ)-y ≤ ((x-y:ℕ):ℝ) := by
  have := diff_parts x y
  have := Nat.cast_nonneg (α:=ℝ) (y-x)
  linarith

/-- `F i` are a value and the sizes of the first two derivatives. -/
structure Near (F0 F1 F2 : ℝ) (a0 b0 a1 b1 a2 b2 : ℕ) : Prop where
  l0 : (a0:ℝ) ≤ F0
  h0 : F0 ≤ b0
  l1 : (a1:ℝ) ≤ F1
  h1 : F1 ≤ b1
  l2 : (a2:ℝ) ≤ F2
  h2 : F2 ≤ b2

structure Arms (S D t F0 F1 F2 : ℝ) (a b a' b' c c' : ℕ) : Prop where
  l0 : (a:ℝ) ≤ 8*S^2*F0+8*S*D*t*F1+t^2*D^2*F2
  h0 : 8*S^2*F0+8*S*D*t*F1+t^2*D^2*F2 ≤ b
  l1 : (a':ℝ) ≤ 8*S*D*F1+2*t*D^2*F2
  h1 : 8*S*D*F1+2*t*D^2*F2 ≤ b'
  l2 : (c:ℝ) ≤ D^2*F2
  h2 : D^2*F2 ≤ c'

theorem fine_ok {D a0 b1 a1 b2 : ℕ} (h : fine D a0 b1 a1 b2 = true) :
    D*b1 ≤ unit*a0 ∧ 2*(D*b2) ≤ 8*unit*a1 := by
  simpa only [fine,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq] using h

theorem arms {D a0 b0 a1 b1 a2 b2 : ℕ} {F0 F1 F2 t : ℝ} (n : Near F0 F1 F2 a0 b0 a1 b1 a2 b2)
    (f : fine D a0 b1 a1 b2 = true) (l : -1 ≤ t) (h : t ≤ 1) :
    Arms unit D t F0 F1 F2 (aL D a0 b1) (aH D b0 b1 b2) (bL D a1 b2) (bH D b1 b2) (cc D a2) (cc D b2) := by
  obtain ⟨f0,f1⟩ := fine_ok f
  have S : (0:ℝ) ≤ unit := Nat.cast_nonneg _
  have d : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have p1 : 0 ≤ F1 := (Nat.cast_nonneg _).trans n.l1
  have p2 : 0 ≤ F2 := (Nat.cast_nonneg _).trans n.l2
  have sq : t^2 ≤ 1 := by nlinarith
  have x1 : t*F1 ≤ b1 := by nlinarith [n.h1,mul_nonneg (sub_nonneg.mpr h) p1]
  have x2 : -(b1:ℝ) ≤ t*F1 := by nlinarith [n.h1,mul_nonneg (show 0 ≤ 1+t by linarith) p1]
  have y1 : t*F2 ≤ b2 := by nlinarith [n.h2,mul_nonneg (sub_nonneg.mpr h) p2]
  have y2 : -(b2:ℝ) ≤ t*F2 := by nlinarith [n.h2,mul_nonneg (show 0 ≤ 1+t by linarith) p2]
  have z1 : t^2*F2 ≤ b2 := by nlinarith [n.h2,mul_nonneg (sub_nonneg.mpr sq) p2]
  have z2 : 0 ≤ t^2*F2 := mul_nonneg (sq_nonneg _) p2
  have SS := mul_nonneg S S
  have SD := mul_nonneg S d
  have DD := mul_nonneg d d
  constructor
  · simp only [aL,Nat.mul_eq,Nat.sub_eq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub f0]
    nlinarith [mul_le_mul_of_nonneg_left n.l0 SS,mul_le_mul_of_nonneg_left x2 SD,mul_nonneg DD z2]
  · simp only [aH,Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left n.h0 SS,mul_le_mul_of_nonneg_left x1 SD,mul_le_mul_of_nonneg_left z1 DD]
  · simp only [bL,Nat.mul_eq,Nat.sub_eq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub f1]
    nlinarith [mul_le_mul_of_nonneg_left n.l1 SD,mul_le_mul_of_nonneg_left y2 DD]
  · simp only [bH,Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left n.h1 SD,mul_le_mul_of_nonneg_left y1 DD]
  · simp only [cc,Nat.mul_eq,Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left n.l2 DD]
  · simp only [cc,Nat.mul_eq,Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left n.h2 DD]

theorem Near.back {S D t F0 F1 F2 : ℝ} {a b a' b' c c' : ℕ} (h : Arms S D (-t) F0 F1 F2 a b a' b' c c') :
    (a:ℝ) ≤ 8*S^2*F0-8*S*D*t*F1+t^2*D^2*F2 ∧ 8*S^2*F0-8*S*D*t*F1+t^2*D^2*F2 ≤ b ∧
    (a':ℝ) ≤ 8*S*D*F1-2*t*D^2*F2 ∧ 8*S*D*F1-2*t*D^2*F2 ≤ b' := by
  refine ⟨h.l0.trans_eq (by ring),le_of_eq_of_le (by ring) h.h0,h.l1.trans_eq (by ring),le_of_eq_of_le (by ring) h.h1⟩

theorem part_up {x a b : ℝ} {p q : ℕ} (l : a ≤ x) (h : x ≤ b) : ((p:ℝ)-q)*x ≤ p*b-q*a := by
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) p),mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) q)]
theorem part_lo {x a b : ℝ} {p q : ℕ} (l : a ≤ x) (h : x ≤ b) : p*a-q*b ≤ ((p:ℝ)-q)*x := by
  nlinarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) p),mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) q)]

/-- Two values each of `m` and of `x + 2^40` at the knots; the six numbers of `mid`. -/
structure Six (m0 m1 x0 x1 J J' H H' K K' : ℕ) : Prop where
  J : (J:ℝ)-J' = ((m1:ℝ)-m0)*((x1:ℝ)-x0)
  H : (H:ℝ)-H' = m1*((x1:ℝ)-off40)-m0*((x0:ℝ)-off40)
  K : (K:ℝ)-K' = ((m0:ℝ)+m1)*(((x0:ℝ)-off40)+(x1-off40))
theorem six (m0 m1 x0 x1 : ℕ) : Six m0 m1 x0 x1
    (m0*x0+m1*x1-(m0*x1+m1*x0)) (m0*x1+m1*x0-(m0*x0+m1*x1))
    (m1*x1+off40*m0-(m0*x0+off40*m1)) (m0*x0+off40*m1-(m1*x1+off40*m0))
    (m0*x0+m1*x1+(m0*x1+m1*x0)-2*off40*(m0+m1)) (2*off40*(m0+m1)-(m0*x0+m1*x1+(m0*x1+m1*x0))) := by
  constructor <;> rw [diff_parts] <;> push_cast <;> ring

/-- `4 S² D²` times the second derivative of the product of `m`, `x` and a function with the values `F`. -/
def curve (S D t : ℝ) (m0 m1 x0 x1 : ℕ) (F0 F1 F2 : ℝ) : ℝ :=
  ((m1:ℝ)-m0)*((x1:ℝ)-x0)*(8*S^2*F0+8*S*D*t*F1+t^2*D^2*F2) +
  (m1*((x1:ℝ)-off40)-m0*((x0:ℝ)-off40))*(8*S*D*F1+2*t*D^2*F2) +
  ((m0:ℝ)+m1)*(((x0:ℝ)-off40)+(x1-off40))*(D^2*F2)

variable {S D t F0 F1 F2 : ℝ} {m0 m1 x0 x1 J J' H H' K K' a b a' b' c c' : ℕ}
theorem curve_up (s : Six m0 m1 x0 x1 J J' H H' K K') (r : Arms S D t F0 F1 F2 a b a' b' c c') :
    curve S D t m0 m1 x0 x1 F0 F1 F2 ≤ (b*J+b'*H+c'*K)-(a*J'+a'*H'+c*K') := by
  unfold curve
  rw [← s.J,← s.H,← s.K]
  linarith [part_up (p:=J) (q:=J') r.l0 r.h0,part_up (p:=H) (q:=H') r.l1 r.h1,part_up (p:=K) (q:=K') r.l2 r.h2]
theorem curve_lo (s : Six m0 m1 x0 x1 J J' H H' K K') (r : Arms S D t F0 F1 F2 a b a' b' c c') :
    (a*J+a'*H+c*K)-(b*J'+b'*H'+c'*K') ≤ curve S D t m0 m1 x0 x1 F0 F1 F2 := by
  unfold curve
  rw [← s.J,← s.H,← s.K]
  linarith [part_lo (p:=J) (q:=J') r.l0 r.h0,part_lo (p:=H) (q:=H') r.l1 r.h1,part_lo (p:=K) (q:=K') r.l2 r.h2]
/-- The same for a decreasing function; `F1` is the size of its derivative. -/
theorem fall_up (s : Six m0 m1 x0 x1 J J' H H' K K') (r : Arms S D (-t) F0 F1 F2 a b a' b' c c') :
    curve S D t m0 m1 x0 x1 F0 (-F1) F2 ≤ (b*J+b'*H'+c'*K)-(a*J'+a'*H+c*K') := by
  obtain ⟨l0,h0,l1,h1⟩ := Near.back r
  unfold curve
  rw [← s.J,← s.H,← s.K]
  have u := part_up (p:=H') (q:=H) l1 h1
  have v := part_up (p:=J) (q:=J') l0 h0
  have w := part_up (p:=K) (q:=K') r.l2 r.h2
  nlinarith only [u,v,w]
theorem fall_lo (s : Six m0 m1 x0 x1 J J' H H' K K') (r : Arms S D (-t) F0 F1 F2 a b a' b' c c') :
    (a*J+a'*H'+c*K)-(b*J'+b'*H+c'*K') ≤ curve S D t m0 m1 x0 x1 F0 (-F1) F2 := by
  obtain ⟨l0,h0,l1,h1⟩ := Near.back r
  unfold curve
  rw [← s.J,← s.H,← s.K]
  have u := part_lo (p:=H') (q:=H) l1 h1
  have v := part_lo (p:=J) (q:=J') l0 h0
  have w := part_lo (p:=K) (q:=K') r.l2 r.h2
  nlinarith only [u,v,w]

/-- Values and slopes between the knots. -/
theorem curve_eq {m x m' x' g0 g1 g2 : ℝ} {C : ℝ} (hS : S ≠ 0) (hD : D ≠ 0)
    (em : m = (((m0:ℝ)+m1)/2+t*((m1:ℝ)-m0)/2)/S) (ex : x = ((((x0:ℝ)-off40)+(x1-off40))/2+t*((x1:ℝ)-x0)/2)/S)
    (dm : m' = ((m1:ℝ)-m0)/D) (dx : x' = ((x1:ℝ)-x0)/D) :
    4*S^2*D^2*C*(2*m'*x'*g0+2*(m'*x+m*x')*g1+m*x*g2) = curve S D t m0 m1 x0 x1 (C*g0) (C*g1) (C*g2) := by
  subst em ex dm dx
  unfold curve
  field_simp
  ring
end
end Cert.Swift
