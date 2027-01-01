module
public import T30.Net.Table

@[expose] public section

/-! The join of the certificates of a net: intervals are glued, the centres are the minimizer and rounded points, and the
Gram tables of the boxes are compared with the centres. -/
noncomputable section
namespace Net
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option Elab.async false
open Finset T30.Ball T30.Ball.Cert CAP
open scoped RealInnerProductSpace
variable {n : ℕ} {ι : Type}

/-! ### Intervals -/

theorem Clear.glue {X : Config n} {C : ι → Config n} {sep lo m m' hi : ℝ} {a : ι} (h : Clear X C sep a lo m)
    (h' : Clear X C sep a m' hi) (le : m' ≤ m) : Clear X C sep a lo hi := fun Y r l u => by
  rcases le_total (mass (Y - C a)) m with c | c
  · exact h Y r l c
  · exact h' Y r (le.trans c) u

theorem Clear.mono {X : Config n} {C : ι → Config n} {sep lo lo' hi hi' : ℝ} {a : ι} (h : Clear X C sep a lo hi)
    (l : lo ≤ lo') (u : hi' ≤ hi) : Clear X C sep a lo' hi' := fun Y r l' u' => h Y r (l.trans l') (u'.trans u)

/-- A check for all `k` in two parts. -/
theorem allB_app {f : ℕ → Bool} {a m : ℕ} (h : ∀ k < a, f k = true) (g : allB (fun k => f (Nat.add a k)) m = true) :
    ∀ k < Nat.add a m, f k = true := fun k hk => by
  have hk : k < a + m := hk
  rcases lt_or_ge k a with c | c
  · exact h k c
  · have r : f (Nat.add a (k - a)) = true := allB_iff g (k - a) (by omega)
    rwa [show Nat.add a (k - a) = k from Nat.add_sub_cancel' c] at r

/-! ### The centres -/

/-- The centres of a net: number `0` is the minimizer, the others are rounded points divided by their lengths. -/
def centres (X : Config n) (xc : ℕ → ℕ) {m : ℕ} (a : Fin (m + 1)) : Config n := if a = 0 then X else cen (xc a) n

/-- What is used of the minimizer: it is close to the integer points `x0`, stationary, with energy at most `eU / 2⁶⁴`. -/
structure Ref (x0 eU : ℕ) (X : Config n) : Prop where
  near : ∀ i : Fin n, Close (xPt x0 i) (X i)
  unit : ∀ i, ‖X i‖ = 1
  stat : stationary X
  low : 2 ^ 64 * energy X ≤ eU

/-- The kernel checks of the centres. -/
structure Frames (n m : ℕ) (xc : ℕ → ℕ) (al : ℕ) : Prop where
  unit : ∀ b, 1 ≤ b → b < m + 1 → unitOk (xc b) n = true
  frame : ∀ b < m + 1, frameOk (xc b) n al = true

variable {X : Config n} {xc : ℕ → ℕ} {m al eU : ℕ}

theorem centres_close (r : Ref (xc 0) eU X) (f : Frames n m xc al) (a : Fin (m + 1)) (i : Fin n) :
    ‖centres X xc a i‖ = 1 ∧ Close (xPt (xc a) i) (centres X xc a i) := by
  by_cases h : a = 0
  · subst h
    exact ⟨r.unit i, r.near i⟩
  · have e : centres X xc a = cen (xc a) n := if_neg h
    rw [e]
    exact unit_sound (f.unit a (Nat.one_le_iff_ne_zero.mpr fun c => h (Fin.ext c)) a.isLt) i

/-- A passed certificate clears its interval in the net. -/
theorem Cert.Checks.at {Z : Cert} (h : Z.Checks xc (m + 1)) (r : Ref (xc 0) eU X) (f : Frames n m xc al) (hn : Z.K.n = n)
    (a : Fin (m + 1)) (hx : Z.K.xs = xc a) (hs : Z.still = true → a = 0) (he : eU ≤ Z.eU) :
    Clear X (centres X xc) (Z.sep / 10 ^ 11) a (Z.lo / 2 ^ 34) (Z.hi / 2 ^ 34) := by
  have num : ∀ b < m + 1, ((Fin.ofNat (m + 1) b : Fin (m + 1)) : ℕ) = b := fun b hb => Nat.mod_eq_of_lt hb
  refine h.clear hn (num := fun b => Fin.ofNat (m + 1) b) (fun b i => (centres_close r f b i).1) (fun i => ?_) (fun b hb i => ?_) (fun s => ?_) fun _ => ?_
  · have := (centres_close r f a i).2
    rw [← hx] at this
    exact this
  · have := (centres_close r f (Fin.ofNat (m + 1) b) i).2
    rwa [num b hb] at this
  · rw [hs s]
    exact ⟨rfl, r.stat⟩
  · exact r.low.trans (by exact_mod_cast he)

/-- The net from its cleared intervals. -/
theorem tube {sep T R2 : ℝ} (r : Ref (xc 0) eU X) (f : Frames n m xc al) (hc : ∀ a : Fin (m + 1), Clear X (centres X xc) sep a 0 R2)
    (radius : 0 ≤ R2 ∧ R2 < al / 2 ^ 20) (small : 12 * T < (al / 2 ^ 20) ^ 2) (limit : T ≤ al / 2 ^ 20 * R2 - 5 * R2 ^ 2 / 12) :
    Tube X (centres X xc : Fin (m + 1) → Config n) sep T R2 (al / 2 ^ 20) where
  unit a i := (centres_close r f a i).1
  frame a := frame_sound (f.frame a a.isLt) (fun i => (centres_close r f a i).2) fun i => (centres_close r f a i).1
  radius := radius
  small := small
  limit := limit
  chain a _ h0 h1 := ⟨0, R2, h0, h1, hc a⟩

/-! ### The Gram tables -/

/-- The entry `i, j` of a packed Gram table, 40 bits each, units `10⁻¹¹`. -/
noncomputable def gramZ (zt n i j : ℕ) : ℤ := dec 40 40 zt (Nat.add (Nat.mul n i) j)
/-- The table agrees with the integer points up to `50` units. -/
noncomputable def gramOk (xs n zt : ℕ) : Bool :=
  allB (fun i => allB (fun j =>
    Nat.ble (Int.natAbs (Int.sub (Int.mul (dI (xPt xs i) (xPt xs j)) (Int.ofNat 100000000000)) (Int.mul (gramZ zt n i j) (pw 68))))
      (Nat.mul 50 (Nat.pow 2 68))) n) n

theorem gram_sound {xs zt : ℕ} (hu : unitOk xs n = true) (h : gramOk xs n zt = true) (i j : Fin n) :
    |10 ^ 11 * ⟪cen xs n i, cen xs n j⟫ - (gramZ zt n i j : ℝ)| ≤ 64 := by
  have g := Nat.le_of_ble_eq_true (allB_iff (allB_iff h i i.isLt) j j.isLt)
  have e : Int.sub (Int.mul (dI (xPt xs i) (xPt xs j)) (Int.ofNat 100000000000)) (Int.mul (gramZ zt n i j) (pw 68)) =
      dI (xPt xs i) (xPt xs j) * 100000000000 - gramZ zt n i j * 2 ^ 68 := by rw [pw_cast]; rfl
  rw [e] at g
  have g : |dI (xPt xs i) (xPt xs j) * 100000000000 - gramZ zt n i j * 2 ^ 68| ≤ 50 * 2 ^ 68 := by rw [Int.abs_eq_natAbs]; exact_mod_cast g
  have g : |(dI (xPt xs i) (xPt xs j) : ℝ) * 100000000000 - gramZ zt n i j * 2 ^ 68| ≤ 50 * 2 ^ 68 := by exact_mod_cast g
  have sz : ∀ i : Fin n, 2 ^ 34 - 1 ≤ ‖vec (xPt xs i)‖ ∧ ‖vec (xPt xs i)‖ ≤ 2 ^ 34 + 1 := fun i => by
    have h := Nat.le_of_ble_eq_true (allB_iff hu i i.isLt)
    have e : Int.sub (dI (xPt xs i) (xPt xs i)) (pw 68) = dI (xPt xs i) (xPt xs i) - 2 ^ 68 := by rw [pw_cast]; rfl
    rw [e] at h
    have h : |dI (xPt xs i) (xPt xs i) - 2 ^ 68| ≤ 34359738367 := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
    have h : |‖vec (xPt xs i)‖ ^ 2 - 2 ^ 68| ≤ 34359738367 := by rw [norm_vec]; exact_mod_cast h
    obtain ⟨a, b⟩ := abs_le.mp h
    exact ⟨(abs_le_of_sq_le_sq' (by norm_num at a ⊢; linarith) (norm_nonneg _)).2, (abs_le_of_sq_le_sq' (by norm_num at b ⊢; linarith) (by norm_num)).2⟩
  obtain ⟨a1, a2⟩ := sz i
  obtain ⟨b1, b2⟩ := sz j
  set a := ‖vec (xPt xs i)‖ with ha
  set b := ‖vec (xPt xs j)‖ with hb
  have ap : 0 < a := lt_of_lt_of_le (by norm_num) a1
  have bp : 0 < b := lt_of_lt_of_le (by norm_num) b1
  set t : ℝ := ⟪cen xs n i, cen xs n j⟫ with ht
  have D : (dI (xPt xs i) (xPt xs j) : ℝ) = t * (a * b) := by
    rw [ht, cen, cen, real_inner_smul_left, real_inner_smul_right, inner_vec, ← ha, ← hb]
    field_simp
  have t1 : |t| ≤ 1 := by
    have := abs_real_inner_le_norm (cen xs n i) (cen xs n j)
    rwa [(unit_sound hu i).1, (unit_sound hu j).1, one_mul] at this
  have ab : |a * b - 2 ^ 68| ≤ 2 ^ 35 + 1 := by
    have l := mul_le_mul a1 b1 (by norm_num) ap.le
    have u := mul_le_mul a2 b2 bp.le (by norm_num)
    norm_num at l u
    rw [abs_le]
    norm_num
    constructor <;> linarith
  have w : |t * (a * b - 2 ^ 68)| ≤ 2 ^ 35 + 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) t1).trans ab
  rw [D] at g
  obtain ⟨g1, g2⟩ := abs_le.mp g
  obtain ⟨w1, w2⟩ := abs_le.mp w
  norm_num at g1 g2 w1 w2
  rw [abs_le]
  constructor <;> linarith

/-- **The form for the boxes**, with a tolerance of `64` units in the Gram table: `z` holds the Gram entries of the copy in
units of `10⁻¹¹`, `t` is the radius in the same units. -/
theorem box_near [Finite ι] {X : Config n} {C : ι → Config n} {sep T R2 α : ℝ} (N : Tube X C sep T R2 α)
    {Y : Config n} (hy : admissible Y) (sy : stationary Y) (le : energy Y ≤ energy X) (far : Far sep Y) (neq : ¬ Congruent Y X)
    (a : ι) (σ : Equiv.Perm (Fin n)) (z : Fin n → Fin n → ℤ) (t : ℕ)
    (hz : ∀ i j, i < j → |10 ^ 11 * ⟪C a (σ i), C a (σ j)⟫ - (z i j : ℝ)| ≤ 64) (hT : T ≤ 4) (hn : n ≤ 32)
    (ht : (t : ℝ) + 64000 ≤ 10 ^ 11 * T) :
    (t : ℝ) / 10 ^ 11 < pairSum fun i j => (⟪Y i, Y j⟫ - (z i j : ℝ) / 10 ^ 11) ^ 2 := by
  have G := net N hy sy le far neq a σ
  by_contra! h
  set f : Fin n → Fin n → ℝ := fun i j => ⟪Y i, Y j⟫ - (z i j : ℝ) / 10 ^ 11 with hf
  set A := pairSum fun i j => f i j ^ 2 with hA
  have e : gram (C a ∘ σ) Y ≤ pairSum fun i j => (1 + 1 / 2 ^ 26) * f i j ^ 2 + (1 + 2 ^ 26) * (4096 / 10 ^ 22) := by
    refine pairSum_le fun i j ij => ?_
    have w := hz i j ij
    set δ : ℝ := ⟪C a (σ i), C a (σ j)⟫ - (z i j : ℝ) / 10 ^ 11 with hδ
    have d : δ ^ 2 ≤ 4096 / 10 ^ 22 := by
      have : (10 ^ 11 * δ) ^ 2 ≤ 64 ^ 2 := by
        rw [← sq_abs]
        have e : (10:ℝ) ^ 11 * δ = 10 ^ 11 * ⟪C a (σ i), C a (σ j)⟫ - (z i j : ℝ) := by rw [hδ]; ring
        rw [e]
        exact pow_le_pow_left₀ (abs_nonneg _) w 2
      rw [le_div_iff₀ (by positivity)]
      linarith
    have q : ⟪Y i, Y j⟫ - ⟪(C a ∘ σ) i, (C a ∘ σ) j⟫ = f i j - δ := by
      simp only [hf, hδ, Function.comp_apply]; ring
    rw [q]
    have s := sq_nonneg ((1 / 2 ^ 13) * f i j + 2 ^ 13 * δ)
    have := mul_le_mul_of_nonneg_left d (by positivity : (0:ℝ) ≤ 1 + 2 ^ 26)
    linarith
  have A0 : 0 ≤ A := sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> [exact sq_nonneg _; exact le_rfl]
  have c : pairSum (fun _ _ : Fin n => (1:ℝ)) ≤ 1024 := by
    calc pairSum (fun _ _ : Fin n => (1:ℝ)) ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1:ℝ) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => by split <;> norm_num
      _ = (n:ℝ) * n := by simp
      _ ≤ 32 * 32 := by
          have : (n:ℝ) ≤ 32 := by exact_mod_cast hn
          exact mul_le_mul this this (Nat.cast_nonneg _) (by norm_num)
      _ = 1024 := by norm_num
  rw [pairSum_add, pairSum_mul, show pairSum (fun _ _ : Fin n => (1 + 2 ^ 26) * (4096 / 10 ^ 22) : Fin n → Fin n → ℝ) =
    (1 + 2 ^ 26) * (4096 / 10 ^ 22) * pairSum (fun _ _ : Fin n => (1:ℝ)) by rw [← pairSum_mul]; simp only [mul_one]] at e
  have h' : A ≤ (t:ℝ) / 10 ^ 11 := h
  have tT : (t:ℝ) / 10 ^ 11 ≤ T - 64000 / 10 ^ 11 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have := mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ (1 + 2 ^ 26) * (4096 / 10 ^ 22))
  have a4 : A ≤ 4 := by linarith
  norm_num at this e tT
  linarith
end Net
