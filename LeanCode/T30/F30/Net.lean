module
public import T30.N30.Frame
public import T30.N30.XBEnd
public import T30.F30.XForms
public import T30.F30.SForms
public import T30.F30.TForms
public import T30.F30.RForms
public import T30.F30.XS2iForms
public import T30.F30.XS2Forms
public import T30.F30.ST2iForms
public import T30.F30.ST2Forms
public import T30.F30.TR3Forms
public import T30.F30.RX2Forms
public import T30.F30.RX4iForms
public import T30.F30.RX4Forms
public import T30.NetF.C
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! The end of the region for 30 points: the intervals cleared by the certificates of the nine centres, and the net of balls. -/
namespace F30
open Net N30 T30.Ball
set_option autoImplicit false
set_option maxRecDepth 100000
/-- The upper bound of the energy of the minimizer that all certificates use, units `2⁻⁶⁴`. -/
def eU : ℕ := 6633521957982822203392
variable {P : Config 30}
/-- The ball of the minimizer. -/
theorem ballX (r : Ref x0 eU P) : BallOut P ((53000000000 : ℕ) / 10 ^ 11) ((1063433902 : ℕ) / 2 ^ 34) :=
  ((N30.XB.checks 9).ballOut r rfl rfl rfl rfl rfl).mono (show ((1063433902 : ℕ) : ℝ) / 2 ^ 34 ≤ ((1065151889 : ℕ) : ℝ) / 2 ^ 34 by norm_num)
theorem clear0 (r : Ref x0 eU P) : Clear P (centres P xc) ((53000000000 : ℕ) / 10 ^ 11) (0 : Fin 9) ((0 : ℕ) / 2 ^ 34) ((2606186155 : ℕ) / 2 ^ 34) :=
  (Clear.glue (m := ((1065151889 : ℕ) : ℝ) / 2 ^ 34) (m' := ((1061715915 : ℕ) : ℝ) / 2 ^ 34) ((N30.XB.checks 9).at r frames rfl 0 rfl (fun _ => rfl) (le_refl eU))
    (F30.X.forms.at r frames rfl 0 rfl (fun _ => rfl) (le_refl eU) (ballX r)) (by norm_num))
theorem clear1 (r : Ref x0 eU P) : Clear P (centres P xc) ((53000000000 : ℕ) / 10 ^ 11) (1 : Fin 9) ((0 : ℕ) / 2 ^ 34) ((2606186155 : ℕ) / 2 ^ 34) :=
  (F30.S.forms.at r frames rfl 1 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU) (ballX r))
theorem clear2 (r : Ref x0 eU P) : Clear P (centres P xc) ((53000000000 : ℕ) / 10 ^ 11) (2 : Fin 9) ((0 : ℕ) / 2 ^ 34) ((2606186155 : ℕ) / 2 ^ 34) :=
  (F30.T.forms.at r frames rfl 2 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU) (ballX r))
theorem clear3 (r : Ref x0 eU P) : Clear P (centres P xc) ((53000000000 : ℕ) / 10 ^ 11) (3 : Fin 9) ((0 : ℕ) / 2 ^ 34) ((2606186155 : ℕ) / 2 ^ 34) :=
  (F30.R.forms.at r frames rfl 3 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU) (ballX r))
theorem clear4 (r : Ref x0 eU P) : Clear P (centres P xc) ((53000000000 : ℕ) / 10 ^ 11) (4 : Fin 9) ((0 : ℕ) / 2 ^ 34) ((2606186155 : ℕ) / 2 ^ 34) :=
  (Clear.glue (m := ((1168231104 : ℕ) : ℝ) / 2 ^ 34) (m' := ((1159641169 : ℕ) : ℝ) / 2 ^ 34) (F30.XS2i.forms.at r frames rfl 4 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU) (ballX r))
    (F30.XS2.forms.at r frames rfl 4 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU) (ballX r)) (by norm_num))
theorem clear5 (r : Ref x0 eU P) : Clear P (centres P xc) ((53000000000 : ℕ) / 10 ^ 11) (5 : Fin 9) ((0 : ℕ) / 2 ^ 34) ((2606186155 : ℕ) / 2 ^ 34) :=
  (Clear.glue (m := ((1460288880 : ℕ) : ℝ) / 2 ^ 34) (m' := ((1451698946 : ℕ) : ℝ) / 2 ^ 34) (F30.ST2i.forms.at r frames rfl 5 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU) (ballX r))
    (F30.ST2.forms.at r frames rfl 5 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU) (ballX r)) (by norm_num))
theorem clear6 (r : Ref x0 eU P) : Clear P (centres P xc) ((53000000000 : ℕ) / 10 ^ 11) (6 : Fin 9) ((0 : ℕ) / 2 ^ 34) ((2606186155 : ℕ) / 2 ^ 34) :=
  (F30.TR3.forms.at r frames rfl 6 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU) (ballX r))
theorem clear7 (r : Ref x0 eU P) : Clear P (centres P xc) ((53000000000 : ℕ) / 10 ^ 11) (7 : Fin 9) ((0 : ℕ) / 2 ^ 34) ((2606186155 : ℕ) / 2 ^ 34) :=
  (F30.RX2.forms.at r frames rfl 7 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU) (ballX r))
theorem clear8 (r : Ref x0 eU P) : Clear P (centres P xc) ((53000000000 : ℕ) / 10 ^ 11) (8 : Fin 9) ((0 : ℕ) / 2 ^ 34) ((2606186155 : ℕ) / 2 ^ 34) :=
  (Clear.glue (m := ((1288490188 : ℕ) : ℝ) / 2 ^ 34) (m' := ((1279900254 : ℕ) : ℝ) / 2 ^ 34) (F30.RX4i.forms.at r frames rfl 8 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU) (ballX r))
    (F30.RX4.forms.at r frames rfl 8 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU) (ballX r)) (by norm_num))
/-- **The net of balls for 30 points**: nine centres, radius `1.5001` in the Gram distance. -/
theorem tube30 (r : Ref x0 eU P) : Tube P (centres P xc : Fin 9 → Config 30) ((53000000000 : ℕ) / 10 ^ 11) 1.5001 ((2606186155 : ℕ) / 2 ^ 34) ((10442500 : ℕ) / 2 ^ 20) := by
  refine tube_det r frames dets (fun a => ?_) ⟨by positivity, by norm_num⟩ (by norm_num) (by norm_num)
  fin_cases a
  · exact (clear0 r).mono (by norm_num) (by norm_num)
  · exact (clear1 r).mono (by norm_num) (by norm_num)
  · exact (clear2 r).mono (by norm_num) (by norm_num)
  · exact (clear3 r).mono (by norm_num) (by norm_num)
  · exact (clear4 r).mono (by norm_num) (by norm_num)
  · exact (clear5 r).mono (by norm_num) (by norm_num)
  · exact (clear6 r).mono (by norm_num) (by norm_num)
  · exact (clear7 r).mono (by norm_num) (by norm_num)
  · exact (clear8 r).mono (by norm_num) (by norm_num)
end F30
