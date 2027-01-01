module
public import T30.R5.Packed
public import T30.Signed30.NetReady
public import T30.F30.Net
public import T30.N30.Gram
/-!
# The net around the reference configuration

`hasNet` joins the certificates of the net (`F30.Net`), the reference configuration in the frame of these certificates (`Signed30.NetReady`), and the
Gram matrices that the boxes use. The net has nine centres; the boxes use four of them.
-/
@[expose] public section
namespace T30.Ball.Cert.Packed
noncomputable section
open scoped RealInnerProductSpace
open T30.Ball.NetGrams Net
set_option maxRecDepth 100000
def alike (f g : Nat → Nat → Int) : Bool :=
  (List.finRange 30).all fun i => (List.finRange 30).all fun j => i == j || f i.val j.val == g i.val j.val
def slotZ (c i j : Nat) : Int := (at40 c (pid i j) : Int) - 100000000000
theorem alike_spec {f g : Nat → Nat → Int} (h : alike f g = true) (i j : Fin 30) (ne : i ≠ j) : f i.val j.val = g i.val j.val := by
  have q := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j)
  simpa [ne] using q
theorem same0 : alike (slotZ gram0) (gramZ N30.z0 30) = true := by decide +kernel
theorem same1 : alike (slotZ gram1) (gramZ N30.z1 30) = true := by decide +kernel
theorem same2 : alike (slotZ gram2) (gramZ N30.z2 30) = true := by decide +kernel
theorem same3 : alike (slotZ gram3) (gramZ N30.z7 30) = true := by decide +kernel
/-- The table of the first centre belongs to the rounded points; the reference configuration itself has the table `gramInt`. -/
theorem close0 : ((List.finRange 30).all fun i => (List.finRange 30).all fun j =>
    Nat.ble (Int.natAbs (Signed30.Orbit.gramInt i j - gramZ N30.z0 30 i.val j.val)) 60) = true := by decide +kernel
theorem slot_entry (c : Nat) (i j : Fin 30) : entry c i j = slotZ c i.val j.val := rfl
theorem hasNet {d : Thomson30.Parameters} (hd : Thomson30.IsReference d) : HasNet d := by
  obtain ⟨U, h, a, s, e, l, g⟩ := Signed30.Orbit.net_ready hd
  have k : Signed30.Orbit.netXs = N30.x0 := by decide +kernel
  have r : Ref N30.x0 F30.eU (U ∘ Thomson30.X d) := ⟨fun i => k ▸ h i, a.2, s, by unfold F30.eU; exact_mod_cast l⟩
  have far : ∀ (b : Fin 9) (z : ℕ), b ≠ 0 → gramOk (N30.xc b) 30 z = true → ∀ i j : Fin 30,
      |10 ^ 11 * ⟪centres (U ∘ Thomson30.X d) N30.xc b i, centres (U ∘ Thomson30.X d) N30.xc b j⟫ - (gramZ z 30 i j : ℝ)| ≤ 64 := by
    intro b z hb hz i j
    have q : centres (U ∘ Thomson30.X d) N30.xc b = cen (N30.xc b) 30 := if_neg hb
    rw [q]
    exact gram_sound (N30.frames.unit b (Nat.one_le_iff_ne_zero.mpr fun c => hb (Fin.ext c)) b.isLt) hz i j
  refine ⟨U ∘ Thomson30.X d, centres _ N30.xc, _, _, _, _, ?_, F30.tube30 r, ?_, ?_, e, ⟨U, fun i => rfl⟩, ?_⟩
  · norm_num
  · norm_num [radius]
  · norm_num
  · intro k i j ne
    fin_cases k
    · have c := List.all_eq_true.mp (List.all_eq_true.mp close0 i (List.mem_finRange i)) j (List.mem_finRange j)
      have c := Nat.le_of_ble_eq_true c
      have c : |Signed30.Orbit.gramInt i j - gramZ N30.z0 30 i.val j.val| ≤ 60 := by rw [Int.abs_eq_natAbs]; exact_mod_cast c
      have c : |(Signed30.Orbit.gramInt i j : ℝ) - (gramZ N30.z0 30 i.val j.val : ℝ)| ≤ 60 := by exact_mod_cast c
      have q := g i j ne
      have s : entry gram0 i j = gramZ N30.z0 30 i j := alike_spec same0 i j ne
      change |10 ^ 11 * ⟪(U ∘ Thomson30.X d) i, (U ∘ Thomson30.X d) j⟫ - (entry gram0 i j : ℝ)| ≤ 64
      rw [s]
      have := abs_add_le (10 ^ 11 * ⟪(U ∘ Thomson30.X d) i, (U ∘ Thomson30.X d) j⟫ - (Signed30.Orbit.gramInt i j : ℝ))
        ((Signed30.Orbit.gramInt i j : ℝ) - (gramZ N30.z0 30 i.val j.val : ℝ))
      rw [sub_add_sub_cancel] at this
      linarith
    · have q := far 1 N30.z1 (by decide) N30.gram1 i j
      have s : entry gram1 i j = gramZ N30.z1 30 i j := alike_spec same1 i j ne
      change |_ - (entry gram1 i j : ℝ)| ≤ 64
      rw [s]; exact q
    · have q := far 2 N30.z2 (by decide) N30.gram2 i j
      have s : entry gram2 i j = gramZ N30.z2 30 i j := alike_spec same2 i j ne
      change |_ - (entry gram2 i j : ℝ)| ≤ 64
      rw [s]; exact q
    · have q := far 7 N30.z7 (by decide) N30.gram7 i j
      have s : entry gram3 i j = gramZ N30.z7 30 i j := alike_spec same3 i j ne
      change |_ - (entry gram3 i j : ℝ)| ≤ 64
      rw [s]; exact q
end
end T30.Ball.Cert.Packed
