module
public import T30.Scan30.EmptyTwin
public import T30.Scan30.DoubleLaw
public import T30.Scan30.DoublePick
public import T30.Certificates.Gauge.Gauge30G0
public import T30.Certificates.Gauge.Gauge30G1
public import T30.Certificates.Gauge.Gauge30G2

/-!
# Searches without prices of stars, closed block by block

The blocks of a class use one of the three gauges of the face table. `chk0`, `chk1`, `chk2` say that a block has the
rates of its gauge and that none of its face prices is above the gauge. `fair` is the contract of such a search: every
block without star prices whose check passes is paid. All blocks and all pages of a class have the same contract.
-/

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
open T30.Search T30.Twin.Search T30.Twin.Search.Packed T30.Twin.Search.Packed.Wild
namespace T30.Twin.Search.Packed.Pilot.Batch
noncomputable section

noncomputable def tap (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive:=fun _ => Bool) (f 0) (fun k _ => f (Nat.succ k)) n
theorem taps (k : Nat) (f : Nat → Bool) : tap k f = f k := by cases k <;> rfl
noncomputable def every (p : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive:=fun _ => Bool) true (fun k h => bif h then p k else false) n
theorem everySucc (p : Nat → Bool) (n : Nat) : every p (n+1) = (every p n && p n) := by
  change (bif every p n then p n else false) = _
  cases every p n <;> rfl
theorem get {p : Nat → Bool} {n i : Nat} (h : every p n = true) (u : i<n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [everySucc,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with a|a
    · exact a.symm ▸ h.2
    exact ih h.1 a
noncomputable def index (x y z : Nat) :=
  Nat.add (Nat.add (Nat.div (Nat.mul (Nat.mul z (Nat.add z 1)) (Nat.add z 2)) 6)
    (Nat.div (Nat.mul y (Nat.add y 1)) 2)) x
noncomputable def line1 (g z j : Nat) :=
  tap (Nat.shiftRight z (Nat.mul 40 j)) fun t =>
  tap (Nat.land t 262143) fun k =>
  Nat.ble (Nat.land (Nat.shiftRight t 18) 1048575)
    (Nat.land (Nat.shiftRight g (Nat.mul 24
      (index (Nat.mod k 64) (Nat.mod (Nat.div k 64) 64) (Nat.div k 4096)))) 16777215)
theorem seen0 {z n : Nat} (h : every (line1 Common16Gauge30G0 z) n = true) : Gauge0.Double.seen z n = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have t := get h (List.mem_range.mp hi)
  rw [line1,taps,taps] at t
  exact t
theorem seen1 {z n : Nat} (h : every (line1 Common16Gauge30G1 z) n = true) : Gauge1.Double.seen z n = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have t := get h (List.mem_range.mp hi)
  rw [line1,taps,taps] at t
  exact t
theorem seen2 {z n : Nat} (h : every (line1 Common16Gauge30G2 z) n = true) : Gauge2.Double.seen z n = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have t := get h (List.mem_range.mp hi)
  rw [line1,taps,taps] at t
  exact t

def chk0 (t : Tables30) (o : Offer) : Prop :=
  (Gauge0.Double.fits t o.cost=true ∨ (Gauge0.Double.idle o.cost=true ∧ o.nfaces=0)) ∧ Gauge0.Double.seen o.faces o.nfaces=true
def chk1 (t : Tables30) (o : Offer) : Prop :=
  (Gauge1.Double.fits t o.cost=true ∨ (Gauge1.Double.idle o.cost=true ∧ o.nfaces=0)) ∧ Gauge1.Double.seen o.faces o.nfaces=true
def chk2 (t : Tables30) (o : Offer) : Prop :=
  (Gauge2.Double.fits t o.cost=true ∨ (Gauge2.Double.idle o.cost=true ∧ o.nfaces=0)) ∧ Gauge2.Double.seen o.faces o.nfaces=true

def fair (c : Offer → Prop) : Bills := ⟨fun f => ∀ o, o.nstars=0 → c o → f o,fun _ => True⟩

variable {t : Tables30} {Ω : Family} {codes : List Nat} {c : Offer → Prop} {o : Offer} {n : Nat}

theorem nothing {allows : P.PartialKey} {p : P.Entry} (no : ∀ k v, ¬p k v) : P.PriceOK allows p := by
  intro lane _ cs _ _ q f h
  have e : cs = [] := List.eq_nil_iff_forall_not_mem.mpr fun c m => no _ _ (h c m).2
  simp [e]

theorem free (h : o.nstars = 0) : P13 t Ω o := by
  intro T v _ _
  refine nothing fun k f z => ?_
  obtain ⟨j,low,_⟩ := z
  change j < o.nstars at low
  omega

/-- A block with its children. -/
theorem settle (proof : Proved t o) (no : o.nstars=0) (ok : c o) (ends : (terms o).Bound codes)
    (kids : ∀ {Ω : Family}, Context t Ω codes → (fair c).book (P16 t Ω) → ∀ x∈seams o, Refuted t Ω x)
    (ctx : Context t Ω codes) (faces : (fair c).book (P16 t Ω)) : Refuted t Ω o.root :=
  shut ctx proof (free no) (faces o no ok) ends (kids ctx faces)

/-- A pool of blocks that end without children. -/
theorem settles (proof : Many n t o) (no : o.nstars=0) (ok : c o) (ex : o.exits=[])
    (ctx : Context t Ω codes) (faces : (fair c).book (P16 t Ω)) (i : Nat) (hi : i<n) :
    Refuted t Ω (pick n o.root i) := by
  rw [←pickSame]
  have h := checked (one proof hi rfl) ctx.atlas ctx.turn (free (t:=t) (Ω:=Ω) no) (faces o no ok)
  apply h
  change ∀ a ∈ o.exits, _
  rw [ex]
  exact empty

theorem couple {b : Bills} {l r : List Span} (h : Page t n codes b l) (g : Page t n codes b r) :
    Page t n codes b (l++r) := by
  intro Ω ctx p q e k x mem
  rw [List.flatMap_append,List.mem_append] at mem
  exact mem.elim (h ctx p q k x) (g ctx p q k x)
end
end T30.Twin.Search.Packed.Pilot.Batch
end
