module
public import T30.SwiftOK

/-! One edge between two knots, and the whole table. -/
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace Cert.Swift
open T30.One T30.One.Lane T30.One.Lane.Fix T30.Face T30.Node
noncomputable section

theorem lc_of {S : ℝ} {w i : ℕ} {f : ℝ} (hS : S = scale) (h : f*S ≤ (lane w i:ℝ)-U) : f ≤ lc w i := by
  subst hS
  exact (le_div_iff₀ scale_pos).mpr h
theorem close2 {S D X f u : ℝ} (hS : 0 < S) (hD : 0 < D) (e : 2*S^2*D^2*(f*S) = X) (h : X ≤ 2*(S*S)*(D*D)*u) : f*S ≤ u := by
  have p : 0 < 2*S^2*D^2 := by positivity
  apply le_of_mul_le_mul_left _ p
  rw [e]
  exact h.trans_eq (by ring)
theorem close3 {S D X f u : ℝ} (hS : 0 < S) (hD : 0 < D) (e : 2*S^2*D^2*S*(f*S) = X) (h : X ≤ S*(2*(S*S)*(D*D))*u) : f*S ≤ u := by
  have p : 0 < 2*S^2*D^2*S := by positivity
  apply le_of_mul_le_mul_left _ p
  rw [e]
  exact h.trans_eq (by ring)

theorem cap_ok {E v m0 m1 x0 x1 y0 y1 z0 z1 : ℕ} (h : cap E v m0 m1 x0 x1 y0 y1 z0 z1 = true) :
    let D0 := ((x0:ℝ)-off40)*((x1:ℝ)-x0)+((y0:ℝ)-off40)*((y1:ℝ)-y0)+((z0:ℝ)-off40)*((z1:ℝ)-z0)
    let D1 := ((x1:ℝ)-off40)*((x1:ℝ)-x0)+((y1:ℝ)-off40)*((y1:ℝ)-y0)+((z1:ℝ)-off40)*((z1:ℝ)-z0)
    let S2 := ((x1:ℝ)-x0)^2+((y1:ℝ)-y0)^2+((z1:ℝ)-z0)^2;
    -(2*((m1:ℝ)-m0)*D0+m0*S2) ≤ E*((v:ℝ)-U) ∧ -(2*((m1:ℝ)-m0)*D1+m1*S2) ≤ E*((v:ℝ)-U) := by
  simp only [cap,capE,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq] at h
  obtain ⟨a,b⟩ := h
  have p : 2*(x0*x1+y0*y1+z0*z1) ≤ x0*x0+y0*y0+z0*z0+(x1*x1+y1*y1+z1*z1) := by
    have : (2*((x0:ℝ)*x1+y0*y1+z0*z1)) ≤ x0*x0+y0*y0+z0*z0+(x1*x1+y1*y1+z1*z1) := by
      nlinarith [sq_nonneg ((x1:ℝ)-x0),sq_nonneg ((y1:ℝ)-y0),sq_nonneg ((z1:ℝ)-z0)]
    exact_mod_cast this
  have a' := (Nat.cast_le (α:=ℝ)).mpr a
  have b' := (Nat.cast_le (α:=ℝ)).mpr b
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub p,Nat.cast_ofNat] at a' b'
  constructor
  · linear_combination a'
  linear_combination b'

variable {d : Data} {k e : ℕ} {s : ℝ}
theorem model_even (lk : linked d e = true) : model d (2*e) k = body false (arc d k (rawB d e)) (arc d k (rawW d d.w e))
    (arc d k (rawW d d.m e)) (arc d k (rawW d d.A (opp d e))) (arc d k (rawT d e 0)) (arc d k (rawT d e 1)) (arc d k (rawT d e 2)) := by
  simp only [model,bit_mod,show 2*e/2=e by omega,decide_eq_false (show ¬ 2*e%2 ≠ 0 by omega),lk,Bool.cond_true,flipJ,Bool.cond_false]
theorem model_bare (lk : linked d e = false) : model d (2*e) k = T30.One.Lane.Fix.bare (arc d k (rawB d e)) (arc d k (rawW d d.w e)) := by
  simp only [model,bit_mod,show 2*e/2=e by omega,decide_eq_false (show ¬ 2*e%2 ≠ 0 by omega),lk,Bool.cond_false,flipJ]
theorem model_w : (model d (2*e) k).w = arc d k (rawW d d.w e) := by
  cases lk : linked d e
  · rw [model_bare lk];rfl
  rw [model_even lk];rfl

structure Four (d : Data) (k e r w : ℕ) (s : ℝ) : Prop where
  C : (model d (2*e) k).C.dd s ≤ lc r 1
  A : (model d (2*e) k).a.dd s ≤ lc r 2
  B : (model d (2*e) k).b.dd s ≤ lc r 3
  Z : (model d (2*e) k).z.dd s ≤ lc r 4
  N : -(model d (2*e) k).z.dd s ≤ lc w 4

/-- `last` with the bounds of one interval. -/
def test (D g W : ℕ) := last (aL D (pl g 6) (pl g 9)) (aH D (pl g 7) (pl g 9) (pl g 11)) (bL D (pl g 8) (pl g 11))
  (bH D (pl g 9) (pl g 11)) (cc D (pl g 10)) (cc D (pl g 11))
  (aL D (pl g 0) (mi g 2)) (aH D (pl g 1) (mi g 2) (pl g 5)) (bL D (mi g 3) (pl g 5))
  (bH D (mi g 2) (pl g 5)) (cc D (pl g 4)) (cc D (pl g 5))
  (aL D (s0l g) (s1h g)) (aH D (s0h g) (s1h g) (s2h g)) (bL D (s1l g) (s2h g))
  (bH D (s1h g) (s2h g)) (cc D (s2l g)) (cc D (s2h g)) W (Nat.mul W U) (Nat.mul unit W) (Nat.mul (Nat.mul unit W) U)

theorem four_ok {D g r w m0 m1 x0 x1 y0 y1 z0 z1 : ℕ} (sp : SpanK d k) (v : s ∈ Set.Icc (knot d k) (endVal d k))
    (den : DenData (g >>> 80) s) (sg : signs g = true) (pn : Panel D g) (rd : Read d k e m0 m1 x0 x1 y0 y1 z0 z1)
    (hD : at40 d.kn k + D = at40 d.kn (k+1)) (lk : linked d e = true)
    (h : coupled (test D g (wide D)) (Nat.mul D D) r w m0 m1 x0 x1 y0 y1 z0 z1 = true) : Four d k e r w s := by
  have lt : at40 d.kn k < at40 d.kn (k+1) := by have := sp.width; have := sp.trim; omega
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  have eD : (at40 d.kn (k+1):ℝ)-at40 d.kn k = D := by rw [← hD];push_cast;ring
  obtain ⟨t0,t1,_⟩ := place_in sp v
  have V := vals lt rd s
  have sp' := scale_pos
  have uS := T30.One.Lane.unit_cast
  have nr := near_ri den sg
  have nd := near_den den sg
  have ns := near_mul pn nr nd
  have t2 : -1 ≤ -place d k s := by linarith
  have t3 : -place d k s ≤ 1 := by linarith
  have ad := arms nd pn.den t0 t1
  have ar := arms nr pn.ri t2 t3
  have as := arms ns pn.both t2 t3
  rw [uS] at ad ar as
  obtain ⟨a,b,z,c⟩ := body_dd (B:=arc d k (rawB d e)) (w:=arc d k (rawW d d.w e)) (arc_dd d k (rawW d d.m e) s)
    (arc_dd d k (rawW d d.A (opp d e)) s) (arc_dd d k (rawT d e 0) s) (arc_dd d k (rawT d e 1) s) (arc_dd d k (rawT d e 2) s)
  rw [← model_even lk] at a b z c
  have cx := curve_eq (g0:=denJet.v s) (g1:=denJet.d s) (g2:=denJet.dd s) (C:=scale) sp'.ne' dp.ne' V.m V.x (V.m'.trans (by rw [eD])) (V.x'.trans (by rw [eD]))
  have cy := curve_eq (g0:=riJet.v s) (g1:=riJet.d s) (g2:=riJet.dd s) (C:=scale) sp'.ne' dp.ne' V.m V.y (V.m'.trans (by rw [eD])) (V.y'.trans (by rw [eD]))
  have cz := curve_eq (g0:=riJet.v s*denJet.v s) (g1:=riJet.d s*denJet.v s+riJet.v s*denJet.d s)
    (g2:=riJet.dd s*denJet.v s+riJet.v s*denJet.dd s+2*(riJet.d s*denJet.d s)) (C:=scale*scale) sp'.ne' dp.ne' V.m V.z
    (V.m'.trans (by rw [eD])) (V.z'.trans (by rw [eD]))
  rw [show scale*riJet.d s = -(scale*(-riJet.d s)) by ring] at cy
  rw [show scale*scale*(riJet.v s*denJet.v s) = scale*riJet.v s*(scale*denJet.v s) by ring,
    show scale*scale*(riJet.d s*denJet.v s+riJet.v s*denJet.d s) =
      -(scale*(-riJet.d s)*(scale*denJet.v s)-scale*riJet.v s*(scale*denJet.d s)) by ring,
    show scale*scale*(riJet.dd s*denJet.v s+riJet.v s*denJet.dd s+2*(riJet.d s*denJet.d s)) =
      scale*riJet.dd s*(scale*denJet.v s)+scale*riJet.v s*(scale*denJet.dd s)-2*(scale*(-riJet.d s)*(scale*denJet.d s)) by ring] at cz
  simp only [coupled,mid,test,wide,last,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq] at h
  obtain ⟨hc,⟨⟨ha,hb⟩,hz⟩,hn⟩ := h
  have xu := curve_up (six m0 m1 x0 x1) ad
  have yl := fall_lo (six m0 m1 y0 y1) ar
  have yu := fall_up (six m0 m1 y0 y1) ar
  have zu := fall_up (six m0 m1 z0 z1) as
  have zl := fall_lo (six m0 m1 z0 z1) as
  rw [← cx] at xu
  rw [← cy] at yl yu
  rw [← cz] at zu zl
  have ha := (Nat.cast_le (α:=ℝ)).mpr ha
  have hb := (Nat.cast_le (α:=ℝ)).mpr hb
  have hz := (Nat.cast_le (α:=ℝ)).mpr hz
  have hn := (Nat.cast_le (α:=ℝ)).mpr hn
  simp only [Nat.cast_add,Nat.cast_mul (α:=ℝ),Nat.cast_ofNat,uS] at ha hb hz hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨c0,c1⟩ := cap_ok hc
    rw [c]
    apply lc_of rfl
    have p : 0 < (D:ℝ)^2 := by positivity
    apply le_of_mul_le_mul_left _ p
    rw [V.m,V.m',V.x,V.x',V.y,V.y',V.z,V.z',eD]
    have e0 := mul_le_mul_of_nonneg_left c0 (show 0 ≤ (1-place d k s)/2 by linarith)
    have e1 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ (1+place d k s)/2 by linarith)
    refine le_trans (le_of_eq ?_) ((add_le_add e0 e1).trans_eq ?_)
    · field_simp
      ring
    rw [l1_eq];push_cast;ring
  · rw [a]
    apply lc_of rfl
    refine close2 (X:=_) sp' dp rfl ?_
    rw [← l2_eq]
    unfold bend
    linarith only [ha,xu,yl]
  · rw [b]
    apply lc_of rfl
    refine close2 (X:=_) sp' dp rfl ?_
    rw [← l3_eq]
    unfold bend
    linarith only [hb,xu,yu]
  · rw [z]
    apply lc_of rfl
    refine close3 (X:=_) sp' dp rfl ?_
    rw [← l4_eq]
    unfold bend
    linarith only [hz,zu]
  rw [z]
  apply lc_of rfl
  refine close3 (X:=_) sp' dp rfl ?_
  rw [← l4_eq]
  unfold bend
  linarith only [hn,zl]

theorem top_eq (x a b : ℕ) : Nat.land (Nat.shiftRight (Nat.add x (Nat.add a b)) 2392) 20282409603651670423947251286015 =
    atN (Nat.add (Nat.add x a) b) 104 23 := by
  have h : Nat.add x (Nat.add a b) = Nat.add (Nat.add x a) b := (Nat.add_assoc x a b).symm
  rw [h]
  rfl
theorem ceil_le {y c r B l V u : ℕ} (e : u = 100000000000)
    (a : Nat.le (Nat.add (Nat.mul u (Nat.add V c)) y) (Nat.add (Nat.mul u r) l)) (h : l ≤ Nat.mul B u)
    (b : V+1099511627776 ≤ B) (c1 : c < 1099511627776) :
    c+Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul B u) y) 99999999999) l) u ≤ Nat.sub (Nat.add B r) V := by
  subst e
  rw [show ∀ a b, Nat.div a b = a/b from fun _ _ => rfl]
  simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.le_eq] at *
  omega
theorem shift_small : L ≤ Nat.mul big unit := by decide +kernel
theorem mid_small : U+1099511627776 ≤ big := by decide +kernel
theorem third_small (g : ℕ) : at40 g 1 < 1099511627776 := fetch_lt ..
theorem unit_num : unit = 100000000000 := rfl
theorem harmonic_eq (c g : ℕ) : harmonic c g = Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul big unit)
   (atN (Nat.add (Nat.add (Nat.mul c (Nat.shiftRight g 752)) (Nat.shiftLeft 1 2391)) (Nat.shiftLeft 1 2495)) 104 23)) 99999999999) L) unit := rfl
theorem direct_raw (G h c r : ℕ) : direct G h c r = Nat.ble (Nat.add h (Nat.land (Nat.shiftRight (Nat.add (Nat.mul c G) (Nat.add (Nat.shiftLeft 1 2391) (Nat.shiftLeft 1 2495))) 2392) 20282409603651670423947251286015)) (Nat.add (Nat.mul unit r) L) := rfl
theorem direct_eq (G h c r : ℕ) : direct G h c r = Nat.ble (Nat.add h (atN (Nat.add (Nat.add (Nat.mul c G) (Nat.shiftLeft 1 2391)) (Nat.shiftLeft 1 2495)) 104 23)) (Nat.add (Nat.mul unit r) L) := by
  rw [direct_raw,top_eq]
theorem direct_le {g c r : ℕ} (h : direct (Nat.shiftRight g 752) (base g) c r = true) :
    at40 g 1+harmonic c g ≤ unb r := by
  rw [direct_eq] at h
  unfold base at h
  rw [harmonic_eq]
  generalize atN (Nat.add (Nat.add (Nat.mul c (Nat.shiftRight g 752)) (Nat.shiftLeft 1 2391)) (Nat.shiftLeft 1 2495)) 104 23 = y at h ⊢
  exact ceil_le unit_num (Nat.le_of_ble_eq_true h) shift_small mid_small (third_small g)

theorem pull_ok {p q D r v w : ℕ} (h : pull p q D r v w = true) :
    (D:ℝ)*v+2*p*((w:ℝ)-v) ≤ D*((r:ℝ)-U) ∧ (D:ℝ)*w+2*q*((w:ℝ)-v) ≤ D*((r:ℝ)-U) := by
  simp only [pull,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq,Nat.add_eq] at h
  obtain ⟨a,b⟩ := h
  have a' := (Nat.cast_le (α:=ℝ)).mpr a
  have b' := (Nat.cast_le (α:=ℝ)).mpr b
  push_cast at a' b'
  constructor <;> linarith
theorem weight_ok {p q D r v w : ℕ} (sp : SpanK d k) (V : s ∈ Set.Icc (knot d k) (endVal d k))
    (hp : p = at40 d.kn k) (hq : q = at40 d.kn (k+1)) (hD : p+D = q)
    (hv : v = at40 d.w (e*d.k+k)) (hw : w = at40 d.w (e*d.k+(k+1)))
    (h : pull p q D (lane r 0) v w = true) : mrR (model d (2*e) k).w s ≤ lc r 0 := by
  have lt : at40 d.kn k < at40 d.kn (k+1) := by have := sp.width; have := sp.trim; omega
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  have eD : (at40 d.kn (k+1):ℝ)-at40 d.kn k = D := by rw [← hq,← hD,← hp];push_cast;ring
  have eq : (q:ℝ) = p+D := by rw [← hD];push_cast;ring
  obtain ⟨t0,t1,ts⟩ := place_in sp V
  have W := arc_line (s:=s) lt (rawW d d.w e) (rawW_nat _ _ _) (rawW_nat _ _ _)
  rw [← hv,← hw,eD] at W
  rw [eD,← hp] at ts
  obtain ⟨a,b⟩ := pull_ok h
  rw [model_w]
  apply lc_of rfl
  apply le_of_mul_le_mul_left _ dp
  unfold mrR
  rw [W.1,W.2]
  have e0 := mul_le_mul_of_nonneg_left a (show 0 ≤ (1-place d k s)/2 by linarith)
  have e1 := mul_le_mul_of_nonneg_left b (show 0 ≤ (1+place d k s)/2 by linarith)
  have hs := scale_pos
  refine le_trans (le_of_eq ?_) ((add_le_add e0 e1).trans_eq (by ring))
  rw [eq]
  have : (D:ℝ)*(((((v:ℝ)+w)/2+place d k s*((w:ℝ)-v)/2)/scale+2*s*(((w:ℝ)-v)/D))*scale) =
      D*(((v:ℝ)+w)/2+place d k s*((w:ℝ)-v)/2)+2*(s*scale)*((w:ℝ)-v) := by
    field_simp
  rw [this,ts]
  ring

theorem four_bare {r w : ℕ} (lk : linked d e = false) (h : bare r w = true) : Four d k e r w s := by
  simp only [bare,Bool.and_eq_true,Nat.ble_eq,l1_eq,l2_eq,l3_eq,l4_eq] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩ := h
  have z {w i : ℕ} (h : U ≤ lane w i) : (0:ℝ) ≤ lc w i := by
    apply lc_of rfl
    rw [zero_mul]
    exact sub_nonneg.mpr (Nat.cast_le.mpr h)
  have g := model_bare (k:=k) lk
  constructor <;> rw [g]
  · exact z a
  · exact z b
  · exact z c
  · exact z e
  exact neg_zero.trans_le (z f)

theorem cell_split {f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    {p q D E G h c w m x y z r s : ℕ} (H : cell f p q D E G h d e c w m x y z r s = true) :
    direct G h c (lane r 5) = true ∧ pull p q D (lane r 0) (a40 w) (b40 w) = true ∧
    (bif linked d e then coupled f E r s (a40 m) (b40 m) (a48 x) (b48 x) (a48 y) (b48 y) (a48 z) (b48 z) else bare r s) = true := by
  unfold cell at H
  rw [Bool.and_eq_true,Bool.and_eq_true] at H
  exact ⟨H.1.1,H.1.2,H.2⟩
theorem strip_split {f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    {p q D E G h l : ℕ} {rows : ℕ → ℕ} (H : strip f p q D E G h d rows l = true) (he : e < 84) :
    cell f p q D E G h d e (coeff d (2*e)) (two40 d.w (d.k*e+l)) (two40 d.m (d.k*e+l))
    (two48 d.sb (3*(d.k*e)+l)) (two48 d.sb (d.k+(3*(d.k*e)+l))) (two48 d.sb (2*d.k+(3*(d.k*e)+l)))
    (atN (rows (2*e)) 768 l) (atN (rows (2*e+1)) 768 l) = true := forall_ok H e he
theorem bind_to (n : ℕ) (f : ℕ → Bool) : bindN n f = f n := by
  cases n with
  | zero => exact Eq.trans rfl rfl
  | succ n => exact Eq.trans rfl rfl
theorem setup_split {rows : ℕ → ℕ} {l p q D g : ℕ} (H : setup d rows l p q D (wide D) g = true) :
    p < q ∧ signs g = true ∧ panel D g = true ∧
    strip (test D g (wide D)) p q D (Nat.mul D D) (Nat.shiftRight g 752) (base g) d rows l = true := by
  unfold setup at H
  simp only [bind_to] at H
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at H
  exact ⟨Nat.blt_eq.mp H.1.1.1.1,H.1.1.2,H.1.2,H.2⟩
theorem audit_split {t : Tables} {rows : ℕ → ℕ} {l : ℕ} (H : audit d t rows l = true) :
    setup d rows l (at40 d.kn l) (at40 d.kn (l+1)) (Nat.sub (at40 d.kn (l+1)) (at40 d.kn l))
      (wide (Nat.sub (at40 d.kn (l+1)) (at40 d.kn l))) (t.span l) = true := by
  unfold audit at H
  simp only [bind_to] at H
  exact H

theorem few_knots (kn : knots d = true) : d.k ≤ 32 := by
  simp only [knots,Bool.and_eq_true,Nat.ble_eq] at kn
  exact kn.1.1.1.2
theorem turns_split {rows : ℕ → ℕ} {n : ℕ} (h : turns rows n = true) : turned (rows (2*n)) (rows (2*n+1)) = true := by
  unfold turns at h
  exact h
theorem opp_ok {rows : ℕ → ℕ} (kn : knots d = true) (tu : every (turns rows) 84 = true) (n k : ℕ) (hn : n<84) (hk : k<d.k-1) :
    Opp6 (atN (rows (2*n)) 768 k) (atN (rows (2*n+1)) 768 k) :=
  turned_ok (turns_split (forall_ok tu n hn)) (by have := few_knots kn;omega)
theorem den_ok {t : Tables} {a : ℕ → ℕ} (sn : Sensor d t a) (sp : SpanK d k) (hk : k<d.k-1)
    (v : s ∈ Set.Icc (knot d k) (endVal d k)) : DenData (t.span k >>> 80) s := by
  obtain ⟨eq,_,iv⟩ := sn.ending hk
  have f := (sn.atNode hk (show 0≤128 by decide)).loc.pos
  rw [(sn.atNode hk (show 0≤128 by decide)).adr] at f
  simp only [nodeR4,mul_zero,Nat.zero_div,add_zero] at f
  exact inv_ok (by rw [eq];exact v.1) v.2 (by rwa [eq]) (sn.inside sp v) iv
theorem both_ok {t : Tables} {a rows : ℕ → ℕ} (sn : Sensor d t a) (top : topology d = true)
    (sp : SpanK d k) (hk : k<d.k-1) (v : s ∈ Set.Icc (knot d k) (endVal d k)) (H : audit d t rows k = true) (he : e<84) :
    Caps6 d (2*e) k (atN (rows (2*e)) 768 k) s ∧ -(model d (2*e) k).z.dd s ≤ lc (atN (rows (2*e+1)) 768 k) 4 := by
  obtain ⟨lt,sg,pn,st⟩ := setup_split (audit_split H)
  have hD : at40 d.kn k+Nat.sub (at40 d.kn (k+1)) (at40 d.kn k) = at40 d.kn (k+1) := Nat.add_sub_of_le lt.le
  have den := den_ok sn sp hk v
  obtain ⟨c1,c2,c4⟩ := cell_split (strip_split st he)
  have F : Four d k e (atN (rows (2*e)) 768 k) (atN (rows (2*e+1)) 768 k) s := by
    cases lk : linked d e
    · rw [lk,Bool.cond_false] at c4
      exact four_bare lk c4
    rw [lk,Bool.cond_true] at c4
    exact four_ok sp v den sg (panel_ok pn) (read_ok d k e) hD lk c4
  have M := weight_ok (e:=e) (r:=atN (rows (2*e)) 768 k) sp v rfl rfl hD
    ((a40_eq _ _).trans (by rw [show d.k*e+k = e*d.k+k from congrArg (·+k) (Nat.mul_comm _ _)]))
    ((b40_eq _ _).trans (by rw [show d.k*e+k+1 = e*d.k+(k+1) from congrArg (·+(k+1)) (Nat.mul_comm _ _)])) c2
  have R := sn.direct_upper (i:=2*e) sp v top (by omega)
  exact ⟨⟨M,F.C,F.A,F.B,F.Z,unit_add R (direct_le c1)⟩,F.N⟩
theorem audit_ok {t : Tables} {a rows : ℕ → ℕ} (sn : Sensor d t a) (kn : knots d = true) (top : topology d = true)
    (tu : every (turns rows) 84 = true) (au : every (audit d t rows) (d.k-1) = true) : Rated d rows := by
  refine ⟨?_,opp_ok kn tu⟩
  intro dr k hdr X s sl hs
  have he : dr/2 < 84 := by omega
  obtain ⟨p,q⟩ := both_ok (e:=dr/2) sn top (spanK kn sl.index) sl.index ⟨sl.low.trans hs.1,hs.2.trans sl.high⟩
    (forall_ok au k sl.index) he
  rcases show dr=2*(dr/2) ∨ dr=2*(dr/2)+1 by omega with h|h
  · rw [h];exact p
  rw [h];exact p.turn q (opp_ok kn tu _ _ he sl.index)
end
end Cert.Swift
