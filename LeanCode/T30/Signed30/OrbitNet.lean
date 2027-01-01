module
public import T30.Signed30.OrbitValues
public import T30.Signed30.OrbitFrame
public import T30.Net.Table

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Signed30.Orbit
open Thomson30 Net T30.Ball T30.Ball.Cert CAP
open scoped RealInnerProductSpace
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def exactPt (i : I) : V3 ℤ := ⟨coord i 0, coord i 1, coord i 2⟩
def component (v : V3 ℤ) (k : K) : ℤ := ![v.x,v.y,v.z] k
theorem component_cast (v : V3 ℤ) (k : K) : (component v k : ℝ) = vec v k := by
  fin_cases k <;> rfl

theorem rotor_pos : 1 ≤ quatN netRotor := by decide +kernel
theorem rotor_near : ∀ (i : I) (k : K),
    let a := component (quat netRotor reflectNet (exactPt i)) k;
    let b := component (xPt netXs i.val) k;
    -(49152 * quatN netRotor) ≤ a - quatN netRotor * (65536 * b) ∧
    a - quatN netRotor * (65536 * b) ≤ 49152 * quatN netRotor := by decide +kernel

theorem net_close {d : Parameters} (hd : IsReference d) :
    ∃ U : V ≃ₗᵢ[ℝ] V, ∀ i : I, Close (xPt netXs i.val) (U (X d i)) := by
  obtain ⟨U,hu⟩ := quat_sound reflectNet rotor_pos
  refine ⟨U, fun i => ?_⟩
  have hn : ‖(2:ℝ)^50 • X d i - vec (exactPt i)‖ ≤ 2 := by
    refine norm_le_of (b := 1) (fun k => ?_) (by norm_num) (by norm_num)
    have h := (coord_close hd i k).le
    fin_cases k <;> exact h
  have hk (k : K) : |2^34 * U (X d i) k - vec (xPt netXs i.val) k| ≤ 1 := by
    have e := (PiLp.norm_apply_le (U ((2:ℝ)^50 • X d i - vec (exactPt i))) k).trans
      ((U.norm_map _).le.trans hn)
    rw [Real.norm_eq_abs,map_sub,map_smul] at e
    change |2^50 * U (X d i) k - U (vec (exactPt i)) k| ≤ 2 at e
    have h : -(49152 * (quatN netRotor : ℝ)) ≤
        (component (quat netRotor reflectNet (exactPt i)) k : ℝ) - quatN netRotor * (65536 * (component (xPt netXs i.val) k : ℝ)) ∧
        (component (quat netRotor reflectNet (exactPt i)) k : ℝ) - quatN netRotor * (65536 * (component (xPt netXs i.val) k : ℝ)) ≤
        49152 * (quatN netRotor : ℝ) := by exact_mod_cast rotor_near i k
    rw [component_cast,component_cast,hu,PiLp.smul_apply,smul_eq_mul] at h
    have hp : (0:ℝ) < quatN netRotor := by exact_mod_cast (show 0 < quatN netRotor from rotor_pos)
    have f : |U (vec (exactPt i)) k - 65536 * vec (xPt netXs i.val) k| ≤ 49152 := by
      apply le_of_mul_le_mul_left _ hp
      rw [←abs_of_pos hp,←abs_mul,abs_le,abs_of_pos hp]
      constructor <;> linarith
    rw [abs_le] at e f ⊢
    constructor <;> linarith
  exact ⟨hk 0,hk 1,hk 2⟩

/-- In the frame of the stationary centre of the net. -/
theorem net_reference {d : Parameters} (hd : IsReference d) :
    ∃ U : V ≃ₗᵢ[ℝ] V, let Z : Config 30 := U ∘ X d;
      (∀ i : I, Close (xPt netXs i.val) (Z i)) ∧ admissible Z ∧ stationary Z ∧
      energy Z = E (X d) ∧ ∀ i j : I, i ≠ j →
        |10^11 * ⟪Z i,Z j⟫ - (gramInt i j : ℝ)| ≤ 1 := by
  obtain ⟨U,h⟩ := net_close hd
  refine ⟨U,h,⟨U.injective.comp hd.2.1.2,fun i => (U.norm_map _).trans (hd.2.1.1 i)⟩,?_,?_,?_⟩
  · intro i
    have s := congrArg U (hd.2.2 i)
    simp only [map_sum,map_smul,map_sub,map_zero] at s
    simp only [Function.comp_apply,←map_sub,U.norm_map,U.inner_map_map]
    simpa only [map_sub] using s
  · simp only [energy,pairSum,E,Finset.sum_filter,one_div,Function.comp_apply,←map_sub,U.norm_map]
  · intro i j ne
    simp only [Function.comp_apply,U.inner_map_map]
    exact (gram_close hd i j ne).le

theorem reference :
    ∃ d : Parameters, IsReference d ∧ (∀ s, IsReference s → s = d) ∧
      Symmetric (X d) ∧ EnergyRange (X d) := by
  obtain ⟨d,h,u⟩ := exists_unique_reference
  exact ⟨d,h,u,R.x_perm d,energy_bounds h⟩

theorem of_global (classification : ∀ d, IsReference d → IsUniqueMinimizer (X d)) : Statement := by
  obtain ⟨d,h,u,s,e⟩ := reference
  exact ⟨d,h,u,s,e,classification d h⟩
end Signed30.Orbit

-- The local theorem audit includes private lemmas.
