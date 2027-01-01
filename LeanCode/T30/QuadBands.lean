module
public import T30.QuadCheck
public import T30.QuadData

@[expose] public section
noncomputable section
namespace T30.Quad
set_option maxHeartbeats 1500000

def pos (a : Box) (i : Aff) := decide (0 ≤ i.a*scale + i.b*a.lo ∧ 0 ≤ i.a*scale + i.b*a.hi)

def cover (m : ℤ) : List Band → Bool
  | [] => decide (1085800000000 ≤ m)
  | b::l => decide (b.x.lo ≤ m) && pos b.x b.outer && pos b.x b.rim && pos b.x b.hinge && cover b.x.hi l

theorem cover_true : cover 530000000000 bands = true := by decide +kernel

theorem lo_pos (t : Aff) (d : ℤ) (h : 0 ≤ t.a*scale + t.b*d) : 0 ≤ t.val (rd d) := by
  have g : (0:ℝ) ≤ t.a*scale + t.b*d := by exact_mod_cast h
  have sp := spos
  unfold Aff.val rd
  field_simp
  linarith

theorem pos_sound {a : Box} {i : Aff} (h : pos a i = true) {x : ℝ} (hx : Has a x) : 0 ≤ i.val x := by
  simp only [pos,decide_eq_true_eq] at h
  rcases le_total 0 (rd i.b) with hh|hh
  · exact (lo_pos i a.lo h.1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx.1 hh))
  · exact (lo_pos i a.hi h.2).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left hx.2 hh))

def Good (x : ℝ) (b : Band) := Has b.x x ∧ 0 ≤ b.outer.val x ∧ 0 ≤ b.rim.val x ∧ 0 ≤ b.hinge.val x
def Range (x : ℝ) := 0.53 ≤ x ∧ x ≤ 1.0858

theorem get_band {x : ℝ} (hx : Range x) : ∃ b ∈ bands, Good x b := by
  have h (l : List Band) (m : ℤ) (ok : cover m l = true) (lo : rd m ≤ x) (nil_lt : l = [] → rd m < x) : ∃ b ∈ l, Good x b := by
    induction l generalizing m with
    | nil =>
      simp only [cover,decide_eq_true_eq] at ok
      exfalso
      have := (rd_le.mpr ok).trans lo
      norm_num [rd,scale] at this
      have hn := lt_of_le_of_lt (rd_le.mpr ok) (nil_lt rfl)
      norm_num [rd,scale] at hn
      linarith [hx.2]
    | cons b l ih =>
      simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at ok
      rcases le_or_gt x (rd b.x.hi) with he|he
      · have hb : Has b.x x := ⟨(rd_le.mpr ok.1.1.1.1).trans lo,he⟩
        exact ⟨b,List.mem_cons_self,hb,pos_sound ok.1.1.1.2 hb,pos_sound ok.1.1.2 hb,pos_sound ok.1.2 hb⟩
      obtain ⟨c,hc,g⟩ := ih _ ok.2 he.le (fun _ => he)
      exact ⟨c,List.mem_cons_of_mem _ hc,g⟩
  refine h _ _ cover_true ?_ (by simp [bands])
  exact le_trans (by norm_num [rd,scale] : rd 530000000000 ≤ 0.53) hx.1

open Classical in
def pick (x : ℝ) := if h : Range x then Classical.choose (get_band h) else band0

theorem pick_good {x : ℝ} (hx : Range x) : pick x ∈ bands ∧ Good x (pick x) := by
  rw [pick,dif_pos hx]
  exact Classical.choose_spec (get_band hx)

def bounds (x : ℝ) (i : Style) := style qp.nu (pick x) i
def part (i : Style) (x y z : ℝ) := score qp (bounds x i) x y z
def total (d : Kind) (x y z : ℝ) := part d.i x y z + part d.j y z x + part d.k z x y
def order (d : Kind) (x y z : ℝ) := (d.ab = true → x ≤ y) ∧ (d.bc = true → y ≤ z)
def Covered (d : Kind) := ∀ a ∈ bands, ∀ b ∈ bands, ∀ c ∈ bands, ∃ t, checkBand qp d a b c t = true
structure Proof : Prop where
  radial : ∀ a ∈ bands, ∀ s : Style, valid (style qp.nu a s).kernel a.x (s.axis a) = true
  core : Covered kind0
  border : Covered kind1
  plain : Covered kind2
  back : Covered kind3

def Feasible (x y z : ℝ) := Range x ∧ Range y ∧ Range z ∧ 0 ≤ cap (rd qp.p) x y z ∧ (x < 0.868 ∨ y < 0.868 ∨ z < 0.868)

theorem apply_bands (H : Proof) {d : Kind} (h : Covered d)
    {x y z : ℝ} (r : Feasible x y z) (o : order d x y z) :
    rd d.L ≤ total d x y z := by
  obtain ⟨hx,hy,hz,c,sh⟩ := r
  have a := pick_good hx
  have b := pick_good hy
  have e := pick_good hz
  obtain ⟨t,ok⟩ := h _ a.1 _ b.1 _ e.1
  have active0 : active (pick x) (pick y) (pick z) = true := by
    have low {x : ℝ} (e : Range x) (sh : x < 0.868) : (pick x).x.lo < 868000000000 := by
      have h := (pick_good e).2.1.1
      norm_num [rd,scale] at h
      have z : ((pick x).x.lo : ℝ) < 868000000000 := by linarith
      exact_mod_cast z
    unfold active
    exact decide_eq_true <| sh.imp (low hx) (Or.imp (low hy) (low hz))
  have len (s : Style) (w : Band) : (style qp.nu w s).kernel.length ≤ 24 := by
    cases s <;> change 24 ≤ 24 <;> exact le_rfl
  simp only [checkBand,active0,Bool.not_true,Bool.false_or] at ok
  exact check_sound (P:=qp) (D:=d) (len d.i _) (len d.j _) (len d.k _) (by linarith [hx.1]) (by linarith [hy.1]) (by linarith [hz.1])
    o.1 o.2 c a.2.1 b.2.1 e.2.1 (H.radial _ a.1 d.i) (H.radial _ b.1 d.j) (H.radial _ e.1 d.k) ok
end T30.Quad

-- The local theorem audit includes private lemmas.
