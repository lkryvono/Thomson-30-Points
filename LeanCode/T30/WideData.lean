module
public import T30.WideRad
@[expose] public section
noncomputable section
namespace T30.Wide
open Two Zonal Finset
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def scale : ℤ := 1000000000000
def plain : List ℤ := [861777929159, 600451902417, 380033585017, 215042959014, 106515671876, 44795659361, 15234446501, 3825621693, 561706427, 200000, 200000, 48698724, 105086734, 145095982, 131784349, 74849618, 21571631, 200000, 200000, 1388642, 200000, 200000, 1367724, 1500562]
theorem plain_floor {r : ℝ} (h : 0.869 < r) (u : r ≤ 2) :
    serD 0 plain (1-r^2/2) / scale < r⁻¹ := by
  apply resid_sound (X:=2^1712) (H:=2^1711) (n:=49) (d:=1000000) (c:=869000) (l:=[1151750, 1434500, 1717250, 2000000])
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · linarith
  · push_cast; linarith
  · change _ ≤ ((2000000 : ℤ) : ℝ)
    push_cast;linarith
def mix : List ℤ := [857306425456, 588002994576, 362219069962, 195395126254, 88552271987, 31086119766, 6760964936, -77364856, -494847980, 0, 0, -164659152, -131887807, 41929635, 148156852, 116169413, 36987138, 0, 0, 1051039, 0, 0, -956501, -1182633]
theorem mix_floor {r : ℝ} (h : 0.869 < r) (u : r ≤ 2) :
    serD 0 mix (1-r^2/2) / scale < r⁻¹ := by
  apply resid_sound (X:=2^1712) (H:=2^1711) (n:=49) (d:=1000000) (c:=869000) (l:=[1010375, 1151750, 1434500, 1717250, 2000000])
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · linarith
  · push_cast; linarith
  · change _ ≤ ((2000000 : ℤ) : ℝ)
    push_cast;linarith
def both : List ℤ := [0, 575812576281, 345240008536, 177542760455, 73618573265, 21572587737, 3000717211, 1764546, 436288031, 200000, 200000, 559100867, 166037902, 12298024, 166987629, 180939059, 64211155, 200000, 200000, 1113435, 200000, 200000, 945278, 1264703]
theorem matrices : ∀ l : Fin 23, 0 < plain.getD (l.val+1) 0 ∧
    mix.getD (l.val+1) 0 ^ 2 ≤ plain.getD (l.val+1) 0 * both.getD (l.val+1) 0 := by decide +kernel
end T30.Wide
