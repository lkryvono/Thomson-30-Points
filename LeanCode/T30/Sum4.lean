module
public import T30.Bill

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace T30.One
open Finset CaseGeometry Cert
open scoped RealInnerProductSpace
noncomputable section

structure Accounts where
  m : Harmonic
  ψ : Matrix30
  free : Pair30 → ℝ
  S : Finset ℕ
  tr : ℕ → Transfer
  k : Pair30 → Label
  l : Pair30 → Label
  h : Label → ℝ
  w : Pair30 → ℝ  -- half the affine weight, since T30.corner is twice the cosine
  cost : ℕ → ℝ
def Accounts.dst (a : Accounts) (e : ℕ) := (a.tr e).pair
def Accounts.idle (a : Accounts) {Y : Config} (A : Faceted Y) :=
  T30.Face.nonedges A \ a.S.image a.dst
def Accounts.coupled (a : Accounts) (Y : Config) :=
  ∑ e ∈ a.S, ((a.tr e).left Y + (a.tr e).right Y)

structure LocalRules (q : B4.Pack) {Y : Config} (A : Faceted Y) (a : Accounts) : Prop where
  fees : FaceRule q a.cost
  assigned : ∀ e ∈ a.S, role q.r.d (pid (a.dst e).1 (a.dst e).2) = 128+e
  sorted : ∀ e ∈ a.S, (a.dst e).1 < (a.dst e).2
  supports : ∀ e ∈ a.S, (a.tr e).Support Y a.ψ
  independent : ∀ n ∈ a.idle A, a.free n ≤ a.ψ n.1 n.2
  unpaid : (q.r.d.free:ℝ)/scale ≤ ∑ n ∈ a.idle A, a.free n
  incidence : ∀ e ∈ A.edges, a.k e ≠ a.l e ∧ {e.1,e.2,a.k e} ∈ A.tiles ∧ {e.1,e.2,a.l e} ∈ A.tiles ∧ 0 ≤ a.w e
  regroup : bill a.cost 0 q.r.faces =
    (∑ e ∈ A.edges, a.ψ e.1 e.2) - (∑ e ∈ A.edges, tilt Y a.k a.l a.w e) +
      (∑ i, a.h i * spherical A i) + a.coupled Y
  balance : cap + a.m.trace + debit q.r.d + ∑ i, a.h i * (2*Real.pi) ≤
    (q.r.d.free:ℝ)/scale + q.r.d.debt/scale
  rounding : ∀ i j, i < j → ∃ p b : ℝ,
    a.m.val Y i j = ((chord Y i j)⁻¹ - a.ψ i j) +
      2*(p * Zonal.P 1 ⟪Y i,Y j⟫ + b * Zonal.P 2 ⟪Y i,Y j⟫) ∧
    |p - (q.r.d.mu:ℝ)/scale * center q.r.d i j| ≤ 1/scale ∧
    |b + ((q.r.d.mu:ℝ)/scale)/3| ≤ 1/scale

variable {q : B4.Pack} {Y : Config} {A : Faceted Y} {a : Accounts}

theorem nonedges_pay (hy : admissible Y) (code : Matches A q.r.d) (r : LocalRules q A a) :
    (q.r.d.free:ℝ)/scale + a.coupled Y ≤ ∑ n ∈ T30.Face.nonedges A, a.ψ n.1 n.2 := by
  have sub : ∀ e ∈ a.S, a.dst e ∈ T30.Face.nonedges A := by
    intro e he
    have lt := r.sorted e he
    refine (T30.Face.nonedge_mem A _).mpr ⟨lt, ?_⟩
    intro z
    have c := (code _ _ lt.ne).mpr z
    rw [r.assigned e he] at c
    have l := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp c).2
    omega
  have inj := assigned_inj (S:=a.S) (q:=a.dst) (role:=fun n => role q.r.d (pid n.1 n.2))
    (index:=id) Function.injective_id r.assigned
  apply le_trans (add_le_add_left r.unpaid _)
  apply assign sub inj (ψ:=fun n => a.ψ n.1 n.2) (a:=fun e => (a.tr e).left Y)
    (b:=fun e => (a.tr e).right Y) r.independent
  intro e he
  obtain ⟨hp,hm,hc⟩ := r.supports e he
  exact opposite_pair _ _ hy _ _ _ hp hm hc

theorem lower (hg : Ready30 A) (code : Matches A q.r.d) (ok : B4.check q = true)
    (r : LocalRules q A a) : cap + ball q.r.d Y < energy Y := by
  have shift : pairs a.ψ - a.m.trace - debit q.r.d ≤ energy Y - ball q.r.d Y := by
    apply effective hg.geo.admiss
    intro i j ij
    obtain ⟨p,b,e,g,f⟩ := r.rounding i j ij
    have v := roundPair (hg.geo.admiss.2 i) (hg.geo.admiss.2 j) e g f
    rw [show 4*(1/scale) = 4/scale by ring] at v
    linarith only [v]
  have angleEq : ∀ i, spherical A i = 2*Real.pi :=
    A.angle_sum hg.geo.admiss (by norm_num : (0:ℝ)≤0.837) hg.geo.cap hg.geo.facial
  have tilts : 0 ≤ ∑ e ∈ A.edges, tilt Y a.k a.l a.w e := by
    refine sum_nonneg fun e he => ?_
    obtain ⟨ne,t,s,w⟩ := r.incidence e he
    exact mul_nonneg w (turn_sign hg.geo.admiss hg.geo.cap A ne t s).1
  have eq := r.regroup
  simp only [angleEq] at eq
  have split : (∑ n ∈ T30.Face.nonedges A, a.ψ n.1 n.2) +
      (∑ n ∈ A.edges, a.ψ n.1 n.2) = pairs a.ψ := by
    rw [← pairs_all]
    exact sum_sdiff (show A.edges ⊆ T30.Face.Pairs from filter_subset _ _)
  linarith only [head_lower ok r.fees,eq,nonedges_pay hg.geo.admiss code r,split,r.balance,tilts,shift]

theorem public_energy (Y : Config) : energy Y = Thomson30.E Y := by
  simp only [energy, Thomson30.E, Finset.sum_filter,one_div]

end
end T30.One
