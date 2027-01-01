module
public import T30.StepsC
public import T30.CapBase

@[expose] public section
namespace T30.Two
theorem support30 {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U) : Cap Y 0.837 := by
  by_contra no
  obtain ⟨n,H,hn,lo,hi,top,a,inj,onA,spread⟩ :=
    spread_plane hy.1 (by norm_num) (by norm_num) (cap826 hy.1 hu) no
  have side : ∀ j, 530/1000 ≤ ‖Y (a j) - Y (a (j+1))‖ := by
    intro j
    have ne := inj.ne ((by decide : ∀ j : Fin 3, j ≠ j+1) j)
    have h := separation30 hy hu _ _ ne
    rw [chord] at h; linarith
  exact planeCExclude hy hu hn top a inj onA side spread (by linarith) (by linarith)
end T30.Two

-- The local theorem audit includes private lemmas.
