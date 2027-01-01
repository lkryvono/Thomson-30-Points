module
public import T30.TiltStock
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace T30.Trial
open Lanes Axes
open Face Face.P16 Face.Jet
noncomputable section
variable {c : Axes.Source}
theorem Stock.raw_ok (a : Trial.Stock)
    (z : a.Proven c false) :
    Search.P.RawOK (valid (c.outer.c c.L).price (wage a.W) (fee c.P)) (prices false a.T) := by
  apply raw_sorted
  intro i j k ij jk hk r u v d
  obtain ⟨hl,x,y,b⟩ := key_all (a.has_keys z) (i:=i) (j:=j) (k:=k) ⟨ij,jk,hk⟩
  let l := readRow false a.T i j k
  have g : Point (c.outer.c c.L).price (wage a.W) (fee c.P) (target false l) (lab false l 0) (lab false l 1) (lab false l 2) r u v :=
    a.all z d _ hl
  change lab false l 0 = i at x
  change lab false l 1 = j at y
  change lab false l 2 = k at b
  rw [x,y,b] at g
  exact (point_iff ..).mp g

theorem Stock.fold_ordered (a : Trial.Stock)
    (z : a.Proven c true)
    (i j k : ℕ) (ij : i≤j) (jk : j≤k) (hk : k<36) :
    foldValid (c.outer.c c.L).price (wage a.W) (fee c.P) i j k (target true (readRow true a.T i j k)) := by
  intro r u v d
  obtain ⟨hl,x,y,b⟩ := key_all (a.has_keys z) (i:=i) (j:=j) (k:=k) ⟨ij,jk,hk⟩
  have g := a.all z d _ hl
  change (folded (c.outer.c c.L).price (wage a.W) (fee c.P)).proves true
    (row a.T _) r u v at g
  have low := fun {j : ℕ} (hj : j<3) => foldLow (a.has_keys z) hl hj
  unfold Scheme.proves Point at g
  rw [foldBridge (by decide : 0<3) (low (by decide)),foldBridge (by decide : 1<3) (low (by decide)),
    foldBridge (by decide : 2<3) (low (by decide))] at g
  unfold readRow at x y b
  rw [x,y,b] at g
  exact g

theorem Stock.fold_ok (a : Trial.Stock)
    (z : a.Proven c true) :
    ∀ i j k, i<36 → j<36 → k<36 → foldValid (c.outer.c c.L).price (wage a.W) (fee c.P) i j k (prices true a.T i j k) := by
  intro i j k hi hj hk
  have e := a.fold_ordered z
  unfold prices Face.P16.normalize
  split
  · split
    · exact e i j k (by omega) (by omega) hk
    · split
      · exact (e i k j (by omega) (by omega) hj).rot.swap.rot.rot
      · exact (e k i j (by omega) (by omega) hj).rot
  · split
    · exact (e j i k (by omega) (by omega) hk).swap
    · split
      · exact (e j k i (by omega) (by omega) hi).rot.rot
      · exact (e k j i (by omega) (by omega) hi).rot.swap
end
end T30.Trial
namespace T30.Trial.Stock
open Rims Outer Face Lanes Axes
noncomputable section
variable (p : Trial.Stock) (c : Axes.Source) (B : Labels.Vec) (b : ℤ)
def table : Labels.Rates := ⟨b,wage p.W,B,prices false p.T⟩
def ready (l u : Partition) :=
  (c.health && c.outer.baseline (b+3596039460000) && c.limits B l u) = true ∧ p.Proven (c.signed 4) false

theorem table_ok {l u : Partition} (h : p.ready c B b l u) :
    Labels.TableOK (table p B b) (c.outer.c c.L).price (four c.P) := by
  simp only [ready,Axes.Source.limits,Bool.and_eq_true] at h
  obtain ⟨⟨⟨v,d⟩,⟨⟨⟨a1,a2⟩,a3⟩,a4⟩⟩,z⟩ := h
  refine ⟨c.valid v,?_,?_,?_⟩
  · have e := c.base v d
    change (b:ℝ) ≤ _
    norm_num [P16.S] at e ⊢
    linarith only [e]
  · intro r hr
    exact ⟨Duo.bound a1 hr,Duo.bound a2 hr,Duo.bound a3 hr,Duo.bound a4 hr⟩
  · intro i j k hi hj hk r t v d
    simp only [Trial.Stock.table,P16.score,P16.corner,four_eq c.P (Nat.mod_lt i (by decide : 0<9)),
      four_eq c.P (Nat.mod_lt j (by decide : 0<9)),four_eq c.P (Nat.mod_lt k (by decide : 0<9))]
    exact p.raw_ok z i j k hi hj hk r t v d

def foldReady (Q : ℕ → ℤ) :=
  (c.health && c.outer.baseline (56*b+3596039459040) &&
  every (fun i => decide (10000000000*Q i ≤ -2*FP.πup*wage p.W i)) 6) = true ∧
    p.Proven (c.signed 5) true

theorem fold_valid {Q : ℕ → ℤ} (h : p.foldReady c b Q) :
    (FP.Fold.mk (c.outer.c c.L).price (wage p.W) (fee (signs c.P 5))
      (prices true p.T) b Q).Valid := by
  simp only [foldReady,Bool.and_eq_true] at h
  obtain ⟨⟨⟨v,d⟩,tests⟩,z⟩ := h
  refine ⟨c.valid v,?_,?_,?_,p.fold_ok z⟩
  · have e := c.base v d
    norm_num [FP.V,P16.S] at e ⊢
    linarith only [e]
  · intro i hi
    exact ⟨Int.natCast_nonneg _,of_decide_eq_true (all_true tests i hi)⟩
  · intro i hi j hj r
    exact flip c.P (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj) r

end
end T30.Trial.Stock
