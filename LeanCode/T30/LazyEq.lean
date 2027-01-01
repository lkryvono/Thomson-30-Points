module
public import T30.Lazy
public import T30.AllBeta11
@[expose] public section
/-! The functions of `Lazy` are equal to the original ones. The records and the walks are checked with them. -/
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
namespace Node10
theorem force_to {α : Type} (v : ℕ) (k : ℕ → α) : force v k = k v := Eq.trans rfl rfl
theorem side1L_eq (u : Uni) (tl hh : ℕ) (d : Knot) (p : Pol) (row wor e : ℕ) (v : Base) :
    side1L u tl hh d p row wor e v = side1 u tl hh d p row wor e v := by
  cases u; cases d; cases p; cases v
  simp only [side1L,side1a,side1b,side1c,side1,force_to]
theorem side1AL_eq (u : Uni) (tl hh : ℕ) (d : Knot) (p : Pol) (row e : ℕ) (v : Base) :
    side1AL u tl hh d p row e v = side1A u tl hh d p row e v := by
  cases u; cases d; cases p; cases v
  simp only [side1AL,side1Ab,side1Ac,side1A,force_to]
theorem slackL_eq (f : Face) (g : Geo) (x y z : Side) : slackL f g x y z = slack f g x y z := by
  cases f; cases g; cases x; cases y; cases z
  simp only [slackL,slackB,slack,flat,rest,nine,cosq,force_to]
theorem side3L_eq (l : Bool) (f : Face) (g : Geo) (x y z : Side) : side3L l f g x y z = side3 l f g x y z := by
  rw [side3L,side3,slackL_eq]
theorem dblL_eq (x a s m m' : ℕ) : dblL x a s m m' = dbl x a s m m' := by simp only [dblL,dbl,or1,force_to]
theorem childL_eq (p o : ℕ) : childL p o = child p o := by
  have E (x : ℕ) : grow x = dbl (dbl (dbl x 2 1 kc1 kc2) 18 9 kc3 kc4) 162 81 kc5 kc6 := by
    unfold grow
    cases h : Nat.beq x 0
    · rw [cond_false]; simp only [dblL_eq]
    · rw [cond_true,Nat.eq_of_beq_eq_true h]; rfl
  exact E _
theorem or1_or (x y a : ℕ) : or1 (x ||| y) a = or1 x a ||| or1 y a := by
  apply Nat.eq_of_testBit_eq; intro n
  change ((x ||| y) ||| ((x ||| y) <<< a)).testBit n = ((x ||| (x <<< a)) ||| (y ||| (y <<< a))).testBit n
  simp only [Nat.testBit_or,Nat.testBit_shiftLeft]
  cases x.testBit n <;> cases y.testBit n <;> cases x.testBit (n-a) <;> cases y.testBit (n-a) <;> cases decide (n≥a) <;> rfl
theorem or3_or (x y a b c : ℕ) : or3 (x ||| y) a b c = or3 x a b c ||| or3 y a b c := by simp only [or3,or1_or]
theorem land_or (x y m : ℕ) : Nat.land (x ||| y) m = Nat.land x m ||| Nat.land y m := Nat.and_or_distrib_right x y m
theorem shr_or (x y m : ℕ) : Nat.shiftRight (x ||| y) m = Nat.shiftRight x m ||| Nat.shiftRight y m := Nat.shiftRight_or_distrib
theorem wideL_or (x y : ℕ) : wideL (x ||| y) = wideL x ||| wideL y := by simp only [wideL,land_or,or3_or]
theorem kid_or (x y s : ℕ) : kid (x ||| y) s = kid x s ||| kid y s := by simp only [kid,shr_or,land_or]
theorem dblL_or (x y a s m m' : ℕ) : dblL (x ||| y) a s m m' = dblL x a s m m' ||| dblL y a s m m' := by
  simp only [dblL,or1_or,land_or]
def kid0 (q o : ℕ) : ℕ := dblL (dblL (dblL (Nat.land (Nat.shiftRight q o) km0) 2 1 kc1 kc2) 18 9 kc3 kc4) 162 81 kc5 kc6
theorem kid0_eq (q o : ℕ) : kid0 q o = child q o := by simp only [kid0,child,dblL_eq]
theorem kid0_or (x y o : ℕ) : kid0 (x ||| y) o = kid0 x o ||| kid0 y o := by simp only [kid0,shr_or,land_or,dblL_or]
/-- two functions that respect ||| and agree on the powers of two agree -/
theorem by_bits {f g : ℕ → ℕ} (fo : ∀ x y, f (x ||| y) = f x ||| f y) (go : ∀ x y, g (x ||| y) = g x ||| g y)
    (z : f 0 = g 0) : ∀ N, (∀ n, n<N → f (2^n) = g (2^n)) → ∀ q, q<2^N → f q = g q := by
  intro N
  induction N with
  | zero => intro _ q hq; have : q = 0 := by omega
            rw [this,z]
  | succ N ih =>
    intro h q hq
    have E : q = (q % 2^N) ||| (if q.testBit N then 2^N else 0) := by
      apply Nat.eq_of_testBit_eq; intro n
      rw [Nat.testBit_or,Nat.testBit_mod_two_pow]
      rcases Nat.lt_trichotomy n N with a|a|a
      · split
        · rw [Nat.testBit_two_pow_of_ne (by omega)]; simp [a]
        · simp [a]
      · subst a; split
        · rename_i t; rw [t,Nat.testBit_two_pow_self]; simp
        · rename_i t; simp only [Bool.not_eq_true] at t; simp [t]
      · have big : q.testBit n = false := Nat.testBit_lt_two_pow (hq.trans_le (Nat.pow_le_pow_right (by decide) a))
        rw [big]; split
        · rw [Nat.testBit_two_pow_of_ne (by omega)]; simp [Nat.not_lt.mpr a.le]
        · simp [Nat.not_lt.mpr a.le]
    have L := ih (fun n hn => h n (by omega)) (q % 2^N) (Nat.mod_lt _ (by positivity))
    rw [E,fo,go,L]
    split
    · rw [h N (by omega)]
    · rw [z]
def kidsOK (n : ℕ) : Bool := (fun p => (fun w => Nat.beq (Nat.land w k729) (kid0 p 0) && Nat.beq (kid w 1152) (kid0 p 4) &&
  Nat.beq (kid w 2304) (kid0 p 36) && Nat.beq (kid w 3456) (kid0 p 40) && Nat.beq (kid w 4608) (kid0 p 324) &&
  Nat.beq (kid w 5760) (kid0 p 328) && Nat.beq (kid w 6912) (kid0 p 360) && Nat.beq (kid w 8064) (kid0 p 364)) (wideL p)) (Nat.pow 2 n)
theorem kids_all : Cert.every kidsOK 729 = true := by decide +kernel
theorem kids_zero : kidsOK 730 = true ∧ wideL 0 = 0 := by decide +kernel
theorem kids_bit {n : ℕ} (h : n<729) : kidsOK n = true := by
  have E : ∀ N, Cert.every kidsOK N = true → ∀ n, n<N → kidsOK n = true := by
    intro N; induction N with
    | zero => intro _ n hn; omega
    | succ N ih =>
      intro H n hn
      have H' : (kidsOK N && Cert.every kidsOK N) = true := H
      rw [Bool.and_eq_true] at H'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with a|a
      · exact ih H'.2 n a
      · rw [a]; exact H'.1
  exact E 729 kids_all n h
theorem kids_mask (q o : ℕ) (h : Nat.land (Nat.shiftRight k729 o) km0 = km0) : kid0 (Nat.land q k729) o = kid0 q o := by
  have E : Nat.land (Nat.shiftRight (Nat.land q k729) o) km0 = Nat.land (Nat.shiftRight q o) km0 := by
    have a : Nat.shiftRight (Nat.land q k729) o = Nat.land (Nat.shiftRight q o) (Nat.shiftRight k729 o) := Nat.shiftRight_and_distrib
    rw [a]
    refine (Nat.and_assoc _ _ _).trans ?_
    exact congrArg (Nat.land (Nat.shiftRight q o)) h
  rw [kid0,E,kid0]
theorem wide_mask (q : ℕ) : wideL (Nat.land q k729) = wideL q := by
  have E : Nat.land (Nat.land q k729) k729 = Nat.land q k729 := (Nat.and_assoc _ _ _).trans (congrArg (Nat.land q) (Nat.and_self _))
  rw [wideL,E,wideL]
theorem kid_eq (s o : ℕ) (m : Nat.land (Nat.shiftRight k729 o) km0 = km0)
    (z : kid 0 s = kid0 0 o) (h : ∀ n, n<729 → kid (wideL (Nat.pow 2 n)) s = kid0 (Nat.pow 2 n) o) (q : ℕ) :
    kid (wideL q) s = child q o := by
  rw [←wide_mask,←kid0_eq,←kids_mask q o m]
  have lt : Nat.land q k729 < 2^729 := lt_of_le_of_lt Nat.and_le_right (by decide +kernel)
  exact by_bits (f:=fun q => kid (wideL q) s) (g:=fun q => kid0 q o) (fun x y => by simp only [wideL_or,kid_or]) (fun x y => kid0_or x y o)
    (by rw [kids_zero.2]; exact z) 729 h _ lt
theorem nine9L_eq (a s : ℕ) : nine9L a s = nine9 a s := by simp only [nine9L,nine9b,nine9,or1,force_to]
theorem scatter9L_eq (a : ℕ) : scatter9L a = scatter9 a := by simp only [scatter9L,scatter9,nine9L_eq]
theorem pass9L_eq (a s : ℕ) : pass9L a s = pass9 a s := by
  unfold pass9L
  cases h : Nat.beq a 0
  · rw [cond_false]; simp only [pass9,corners9,or1,scatter9L_eq,force_to]
  · rw [cond_true,Nat.eq_of_beq_eq_true h]
    have Z : Nat.shiftLeft (scatter9 (corners9 0)) 63 = 0 := rfl
    unfold pass9
    rw [force_to,Z]
    exact (Nat.beq_eq.mpr (Nat.and_zero s)).symm
theorem flagsL_eq (s : ℕ) : flagsL s = flags s := by simp only [flagsL,flags,force_to]
theorem accL_eq (p : ℕ) : accL p = acc p := by simp only [accL,acc,and1,force_to]
theorem ch0 (q : ℕ) : Nat.land (wideL q) k729 = child q 0 := kid_eq 0 0 (by decide +kernel) (by decide +kernel) (fun n hn => by
    have H := kids_bit hn
    simp only [kidsOK,Bool.and_eq_true,Nat.beq_eq] at H
    exact (show kid _ 0 = _ from H.1.1.1.1.1.1.1)) q
theorem ch1 (q : ℕ) : kid (wideL q) 1152 = child q 4 := kid_eq 1152 4 (by decide +kernel) (by decide +kernel) (fun n hn => by
    have H := kids_bit hn
    simp only [kidsOK,Bool.and_eq_true,Nat.beq_eq] at H
    exact H.1.1.1.1.1.1.2) q
theorem ch2 (q : ℕ) : kid (wideL q) 2304 = child q 36 := kid_eq 2304 36 (by decide +kernel) (by decide +kernel) (fun n hn => by
    have H := kids_bit hn
    simp only [kidsOK,Bool.and_eq_true,Nat.beq_eq] at H
    exact H.1.1.1.1.1.2) q
theorem ch3 (q : ℕ) : kid (wideL q) 3456 = child q 40 := kid_eq 3456 40 (by decide +kernel) (by decide +kernel) (fun n hn => by
    have H := kids_bit hn
    simp only [kidsOK,Bool.and_eq_true,Nat.beq_eq] at H
    exact H.1.1.1.1.2) q
theorem ch4 (q : ℕ) : kid (wideL q) 4608 = child q 324 := kid_eq 4608 324 (by decide +kernel) (by decide +kernel) (fun n hn => by
    have H := kids_bit hn
    simp only [kidsOK,Bool.and_eq_true,Nat.beq_eq] at H
    exact H.1.1.1.2) q
theorem ch5 (q : ℕ) : kid (wideL q) 5760 = child q 328 := kid_eq 5760 328 (by decide +kernel) (by decide +kernel) (fun n hn => by
    have H := kids_bit hn
    simp only [kidsOK,Bool.and_eq_true,Nat.beq_eq] at H
    exact H.1.1.2) q
theorem ch6 (q : ℕ) : kid (wideL q) 6912 = child q 360 := kid_eq 6912 360 (by decide +kernel) (by decide +kernel) (fun n hn => by
    have H := kids_bit hn
    simp only [kidsOK,Bool.and_eq_true,Nat.beq_eq] at H
    exact H.1.2) q
theorem ch7 (q : ℕ) : kid (wideL q) 8064 = child q 364 := kid_eq 8064 364 (by decide +kernel) (by decide +kernel) (fun n hn => by
    have H := kids_bit hn
    simp only [kidsOK,Bool.and_eq_true,Nat.beq_eq] at H
    exact H.2) q
theorem walkL_eq (l : Bool) (f : Face) (a0 a1 a2 : Way) (t : Tree3) :
    walkL l f a0 a1 a2 t = walk l f a0 a1 a2 t := by
  induction t with
  | nil => rfl
  | node g ok dead c0 c1 c2 c3 c4 c5 c6 c7 h0 h1 h2 h3 h4 h5 h6 h7 =>
    funext x y z m
    change cond (Nat.beq m 0) true
      (x.look fun rx x0 x1 => y.look fun ry y0 y1 => z.look fun rz z0 z1 =>
        walkB (walkC (walkL l f a0 a1 a2 c0) (walkL l f a0 a1 a2 c1) (walkL l f a0 a1 a2 c2) (walkL l f a0 a1 a2 c3)
          (walkL l f a0 a1 a2 c4) (walkL l f a0 a1 a2 c5) (walkL l f a0 a1 a2 c6) (walkL l f a0 a1 a2 c7) x0 x1 y0 y1 z0 z1)
          ok dead m (side3L l f g (get0 rx a0) (get1 ry a1) (get2 rz a2))) =
      force m fun m => cond (Nat.beq m 0) true
      (x.look fun rx x0 x1 => y.look fun ry y0 y1 => z.look fun rz z0 z1 =>
        force (side3 l f g (get0 rx a0) (get1 ry a1) (get2 rz a2)) fun s => force (Nat.land (Nat.land (acc (flags s)) ok) m) fun a =>
        force (Nat.xor m (Nat.land m (Nat.lor a dead))) fun q => pass9 a s && cond (Nat.beq q 0) true
          (walk l f a0 a1 a2 c0 x0 y0 z0 (child q 0) && walk l f a0 a1 a2 c1 x0 y0 z1 (child q 4) &&
           walk l f a0 a1 a2 c2 x0 y1 z0 (child q 36) && walk l f a0 a1 a2 c3 x0 y1 z1 (child q 40) &&
           walk l f a0 a1 a2 c4 x1 y0 z0 (child q 324) && walk l f a0 a1 a2 c5 x1 y0 z1 (child q 328) &&
           walk l f a0 a1 a2 c6 x1 y1 z0 (child q 360) && walk l f a0 a1 a2 c7 x1 y1 z1 (child q 364)))
    simp only [h0,h1,h2,h3,h4,h5,h6,h7,walkB,walkC,walkD,ch0,ch1,ch2,ch3,ch4,ch5,ch6,ch7,pass9L_eq,flagsL_eq,accL_eq,side3L_eq,force_to]
end Node10
namespace T30.Node
open Node10
/-- `route10` and `retry10` with every closed term evaluated once -/
def routeC (u : ℕ → Bool) (s a q : ℕ) : Bool := pass9L a s && cond (Nat.beq q 0) true (u q)
def routeL (s ok z m : ℕ) (u : ℕ → Bool) : Bool := walkB (routeC u) ok z m s
def retryC (u : ℕ → Bool) (s t a b q : ℕ) : Bool := pass9L a s && (pass9L b t && cond (Nat.beq q 0) true (u q))
def retryB (u : ℕ → Bool) (s t m z a b : ℕ) : Bool := retryC u s t a b (Nat.xor m (Nat.land m (Nat.lor (Nat.lor a b) z)))
def retryA (u : ℕ → Bool) (s t ok z m : ℕ) : Bool :=
  retryB u s t m z (Nat.land (Nat.land (accL (flagsL s)) ok) m) (Nat.land (Nat.land (accL (flagsL t)) ok) m)
def boostL (s e n : ℕ) : ℕ := Nat.sub (Nat.add s (Nat.mul (Nat.mul n (Nat.pow 2 40)) o729)) (Nat.mul n e)
def retryL (s ok z n e m : ℕ) (u : ℕ → Bool) : Bool :=
  cond (Nat.beq n 0) (routeL s ok z m u) (Nat.ble n 1048576 && retryA u s (boostL s e n) ok z m)
theorem routeL_eq (s ok z m : ℕ) (u : ℕ → Bool) : routeL s ok z m u = route10 s ok z m u := by
  simp only [routeL,walkB,routeC,route10,pass9L_eq,flagsL_eq,accL_eq,force_to]
theorem retryL_eq (s ok z n e m : ℕ) (u : ℕ → Bool) : retryL s ok z n e m u = retry10 s ok z n e m u := by
  have A (x : ℕ) : accept10 x ok m = Nat.land (Nat.land (acc (flags x)) ok) m := Eq.trans rfl rfl
  have B : boosted s e n = boostL s e n := Eq.trans rfl rfl
  have R (a b : ℕ) : residue10 m a b z = Nat.xor m (Nat.land m (Nat.lor (Nat.lor a b) z)) := Eq.trans rfl rfl
  unfold retryL retry10
  rw [routeL_eq]
  congr 1
  simp only [retryA,retryB,retryC,finish10,pass9L_eq,flagsL_eq,accL_eq,force_to,A,B,R]
def downL (v0 v1 v2 v3 v4 v5 v6 v7 : Runner10) (c0 c1 c2 c3 c4 c5 c6 c7 : Tree3)
    (x0 x1 y0 y1 z0 z1 : Tree1) (q : ℕ) : Bool :=
  walkD (v0 c0) (v1 c1) (v2 c2) (v3 c3) (v4 c4) (v5 c5) (v6 c6) (v7 c7) x0 x1 y0 y1 z0 z1 (wideL q)
theorem downL_eq (v0 v1 v2 v3 v4 v5 v6 v7 : Runner10) (c0 c1 c2 c3 c4 c5 c6 c7 : Tree3)
    (x0 x1 y0 y1 z0 z1 : Tree1) : downL v0 v1 v2 v3 v4 v5 v6 v7 c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 y0 y1 z0 z1 =
      down10 v0 v1 v2 v3 v4 v5 v6 v7 c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 y0 y1 z0 z1 := by
  funext q
  simp only [downL,walkD,down10,ch0,ch1,ch2,ch3,ch4,ch5,ch6,ch7]
def innerL (l : Bool) (f : Node10.Face) (a0 a1 a2 : Way)
    (n e : Nat) (v0 v1 v2 v3 v4 v5 v6 v7 : Runner10) : Runner10 :=
  fun t => Tree3.rec (motive := fun _ => Tree1 → Tree1 → Tree1 → Nat → Bool)
    (fun _ _ _ m => Nat.beq m 0)
    (fun g ok dead c0 c1 c2 c3 c4 c5 c6 c7 _ _ _ _ _ _ _ _ x y z m => cond (Nat.beq m 0) true
        (x.look fun rx x0 x1 => y.look fun ry y0 y1 => z.look fun rz z0 z1 =>
          retryL (side3L l f g (get0 rx a0) (get1 ry a1) (get2 rz a2)) ok dead n e m
            (downL v0 v1 v2 v3 v4 v5 v6 v7 c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 y0 y1 z0 z1))) t
theorem innerL_eq (l : Bool) (f : Node10.Face) (a0 a1 a2 : Way) (n e : Nat) (v0 v1 v2 v3 v4 v5 v6 v7 : Runner10) :
    innerL l f a0 a1 a2 n e v0 v1 v2 v3 v4 v5 v6 v7 = inner10 l f a0 a1 a2 n e v0 v1 v2 v3 v4 v5 v6 v7 := by
  funext t
  cases t with
  | nil => rfl
  | node g ok dead c0 c1 c2 c3 c4 c5 c6 c7 =>
    funext x y z m
    simp only [innerL,inner10,force_to,retryL_eq,side3L_eq,downL_eq]
def walkHintL (l : Bool) (f : Node10.Face) (a0 a1 a2 : Way) (u : Hint10) : Runner10 :=
  Hint10.rec (motive := fun _ => Runner10) (walkL l f a0 a1 a2)
    (fun n e _ _ _ _ _ _ _ _ => innerL l f a0 a1 a2 n e) u
theorem walkHintL_eq (l : Bool) (f : Node10.Face) (a0 a1 a2 : Way) (u : Hint10) :
    walkHintL l f a0 a1 a2 u = walkHint10 l f a0 a1 a2 u := by
  induction u with
  | nil => exact funext (walkL_eq l f a0 a1 a2)
  | node n e c0 c1 c2 c3 c4 c5 c6 c7 h0 h1 h2 h3 h4 h5 h6 h7 =>
    change innerL l f a0 a1 a2 n e (walkHintL l f a0 a1 a2 c0) (walkHintL l f a0 a1 a2 c1) (walkHintL l f a0 a1 a2 c2) (walkHintL l f a0 a1 a2 c3)
      (walkHintL l f a0 a1 a2 c4) (walkHintL l f a0 a1 a2 c5) (walkHintL l f a0 a1 a2 c6) (walkHintL l f a0 a1 a2 c7) =
      inner10 l f a0 a1 a2 n e (walkHint10 l f a0 a1 a2 c0) (walkHint10 l f a0 a1 a2 c1) (walkHint10 l f a0 a1 a2 c2) (walkHint10 l f a0 a1 a2 c3)
      (walkHint10 l f a0 a1 a2 c4) (walkHint10 l f a0 a1 a2 c5) (walkHint10 l f a0 a1 a2 c6) (walkHint10 l f a0 a1 a2 c7)
    rw [innerL_eq,h0,h1,h2,h3,h4,h5,h6,h7]
end T30.Node
namespace T30.Node.Red
open T30.One Lane Lane.Fix Cert T30.Face Est Record Node10
/-- the sum of `packedTail`, all terms at once -/
def tailB (Y M c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 : ℕ) : ℕ :=
  Nat.add (Nat.mul c16 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 16)) M)) (Nat.add (Nat.mul c15 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 15)) M))
  (Nat.add (Nat.mul c14 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 14)) M)) (Nat.add (Nat.mul c13 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 13)) M))
  (Nat.add (Nat.mul c12 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 12)) M)) (Nat.add (Nat.mul c11 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 11)) M))
  (Nat.add (Nat.mul c10 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 10)) M)) (Nat.add (Nat.mul c9 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 9)) M))
  (Nat.add (Nat.mul c8 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 8)) M)) (Nat.add (Nat.mul c7 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 7)) M))
  (Nat.add (Nat.mul c6 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 6)) M)) (Nat.add (Nat.mul c5 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 5)) M))
  (Nat.add (Nat.mul c4 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 4)) M)) (Nat.add (Nat.mul c3 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 3)) M))
  (Nat.add (Nat.mul c2 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 2)) M)) (Nat.add (Nat.mul c1 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 1)) M))
  (Nat.add (Nat.mul c0 (Nat.mod (Nat.shiftRight Y (Nat.mul 5184 0)) M)) 0))))))))))))))))
def tailL (d : Data) (Y : ℕ) : ℕ :=
  tailB Y (Nat.pow 2 5184) (at40 d.tail 0) (at40 d.tail 1) (at40 d.tail 2) (at40 d.tail 3) (at40 d.tail 4) (at40 d.tail 5) (at40 d.tail 6)
    (at40 d.tail 7) (at40 d.tail 8) (at40 d.tail 9) (at40 d.tail 10) (at40 d.tail 11) (at40 d.tail 12) (at40 d.tail 13) (at40 d.tail 14)
    (at40 d.tail 15) (at40 d.tail 16)
theorem sigma17 (f : ℕ → ℕ) : sigma f 17 = Nat.add (f 16) (Nat.add (f 15) (Nat.add (f 14) (Nat.add (f 13) (Nat.add (f 12) (Nat.add (f 11)
    (Nat.add (f 10) (Nat.add (f 9) (Nat.add (f 8) (Nat.add (f 7) (Nat.add (f 6) (Nat.add (f 5) (Nat.add (f 4) (Nat.add (f 3) (Nat.add (f 2)
    (Nat.add (f 1) (Nat.add (f 0) 0)))))))))))))))) := rfl
theorem mul_to (a b : ℕ) : a * b = Nat.mul a b := Eq.trans rfl rfl
theorem tailL_eq (d : Data) (Y : ℕ) : tailL d Y = packedTail d (word17 Y) := by
  unfold packedTail
  rw [sigma17]
  simp only [mul_to,word17,tailL,tailB]
def compareL (d : Data) (n s t k l r : ℕ) (rows : ℕ → ℕ) (u : Uni) (tl hh : ℕ) : Bool :=
  bif linked d n then side1L u tl hh (readK d n k) (readP d n s t)
    (atN (rows (2*n)) 768 k) (atN (rows (2*n+1)) 768 k) (eWord d k l) (packed r)
  else side1AL u tl hh (readK d n k) (readP d n s t)
    (atN (rows (2*n)) 768 k) (eWord d k l) (packed r)
theorem compareL_eq (d : Data) (n s t k l r : ℕ) (rows : ℕ → ℕ) (u : Uni) (tl hh : ℕ) :
    compareL d n s t k l r rows u tl hh = T30.Node.Record.compare d n s t k l r rows u tl hh := by
  unfold compareL T30.Node.Record.compare
  cases linked d n
  · rw [if_neg (by decide),cond_false,side1AL_eq]
  · rw [if_pos rfl,cond_true,side1L_eq]
def partL (d : Data) (n s t : ℕ) (rows : ℕ → ℕ) (l r Y : ℕ) (p : Piece10) :=
  compareL d n s t p.k l r rows p.u (tailL d Y) p.hh
theorem partL_eq (d : Data) (n s t : ℕ) (rows : ℕ → ℕ) : partL d n s t rows = part d n s t rows := by
  funext l r Y p
  unfold partL part
  rw [compareL_eq,tailL_eq]
def railCheckL (d : Data) (rows : ℕ → ℕ) (u : ℕ → TreeU) (r : Rail) :=
  Nat.blt r.n 84 && Nat.blt r.s 65536 && Nat.blt r.t 65536 && every (guardAt d r.n) d.k &&
  every (fun i => rowsOK (one d r.n) (partL d r.n r.s r.t rows) (u i) (r.tree i) 0) 3
theorem rail_lazy {d : Data} {rows : ℕ → ℕ} {u : ℕ → TreeU} {r : Rail} (h : railCheckL d rows u r = true) :
    railCheck d rows u r = true := by
  unfold railCheckL at h
  rw [partL_eq] at h
  exact h
def betaTrialL (d : Data) (geo : ℕ → ℕ → ℕ → Tree3) (f hm goal : ℕ) (long : Bool) (tgt : ℤ)
    (tip : Tip d) (a b c i j k : ℕ) (odd : Bool) (x y z : Edge) :=
  let v := fc hm goal x y z
  let m := roots x.r.extent y.r.extent z.r.extent i j k
  Nat.beq m 0 || (planBool d f a b c v x.shift y.shift z.shift tgt &&
    tip.check ⟨0,i,j,k⟩ (geo i j k) &&
    walkHintL long v (way x.rev odd) (way y.rev odd) (way z.rev odd)
      tip.hint (geo i j k) (x.r.tree i) (y.r.tree j) (z.r.tree k) m)
theorem betaTrialL_eq : @betaTrialL = @betaTrial := by
  funext d geo f hm goal long tgt tip a b c i j k odd x y z
  unfold betaTrialL betaTrial
  simp only [walkHintL_eq]
def walkBetaL (d : Data) (geo : ℕ → ℕ → ℕ → Tree3) (f hm goal : ℕ) (long : Bool) (tgt : ℤ)
    (tips : ℕ → Tip d) (x y z : Edge) :=
  edgeOK d f 0 long x && edgeOK d f 1 long y && edgeOK d f 2 long z &&
  betaTrialL d geo f hm goal long tgt (tips 0) 0 1 2 0 0 0 false x y z &&
  betaTrialL d geo f hm goal long tgt (tips 1) 0 1 2 0 0 1 false x y z &&
  betaTrialL d geo f hm goal long tgt (tips 2) 0 1 2 0 0 2 false x y z &&
  betaTrialL d geo f hm goal long tgt (tips 3) 2 0 1 0 0 1 false z x y &&
  betaTrialL d geo f hm goal long tgt (tips 4) 0 1 2 0 1 1 false x y z &&
  betaTrialL d geo f hm goal long tgt (tips 5) 0 1 2 0 1 2 false x y z &&
  betaTrialL d geo f hm goal long tgt (tips 6) 2 0 1 0 0 2 false z x y &&
  betaTrialL d geo f hm goal long tgt (tips 7) 0 2 1 0 1 2 true x z y &&
  betaTrialL d geo f hm goal long tgt (tips 8) 0 1 2 0 2 2 false x y z &&
  betaTrialL d geo f hm goal long tgt (tips 9) 1 2 0 0 0 1 false y z x &&
  betaTrialL d geo f hm goal long tgt (tips 10) 1 2 0 0 1 1 false y z x &&
  betaTrialL d geo f hm goal long tgt (tips 11) 1 0 2 0 1 2 true y x z &&
  betaTrialL d geo f hm goal long tgt (tips 12) 2 0 1 0 1 1 false z x y &&
  betaTrialL d geo f hm goal long tgt (tips 13) 0 1 2 1 1 1 false x y z &&
  betaTrialL d geo f hm goal long tgt (tips 14) 0 1 2 1 1 2 false x y z &&
  betaTrialL d geo f hm goal long tgt (tips 15) 2 0 1 0 1 2 false z x y &&
  betaTrialL d geo f hm goal long tgt (tips 16) 2 0 1 1 1 2 false z x y &&
  betaTrialL d geo f hm goal long tgt (tips 17) 0 1 2 1 2 2 false x y z &&
  betaTrialL d geo f hm goal long tgt (tips 18) 1 2 0 0 0 2 false y z x &&
  betaTrialL d geo f hm goal long tgt (tips 19) 1 2 0 0 1 2 false y z x &&
  betaTrialL d geo f hm goal long tgt (tips 20) 1 2 0 0 2 2 false y z x &&
  betaTrialL d geo f hm goal long tgt (tips 21) 2 1 0 0 1 2 true z y x &&
  betaTrialL d geo f hm goal long tgt (tips 22) 1 2 0 1 1 2 false y z x &&
  betaTrialL d geo f hm goal long tgt (tips 23) 1 2 0 1 2 2 false y z x &&
  betaTrialL d geo f hm goal long tgt (tips 24) 2 0 1 0 2 2 false z x y &&
  betaTrialL d geo f hm goal long tgt (tips 25) 2 0 1 1 2 2 false z x y &&
  betaTrialL d geo f hm goal long tgt (tips 26) 0 1 2 2 2 2 false x y z
theorem walk_lazy {d : Data} {geo : ℕ → ℕ → ℕ → Tree3} {f hm goal : ℕ} {long : Bool} {tgt : ℤ} {tips : ℕ → Tip d} {x y z : Edge}
    (h : walkBetaL d geo f hm goal long tgt tips x y z = true) : walkBeta d geo f hm goal long tgt tips x y z = true := by
  unfold walkBetaL at h
  rw [betaTrialL_eq] at h
  exact h
end T30.Node.Red
end
