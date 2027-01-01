module
public import T30.Signed30.OrbitJoin
public import T30.Conclusion

/-!
# The energy of the reference configuration

`minimum_ceiling`: the energy of a minimizer is below the bound that all later estimates use.
The reference configuration itself is treated in the modules `Signed30`.
-/

@[expose] public section
namespace T30.Orbit
open Thomson30

theorem ceiling {d : Parameters} (hd : IsReference d) : E (X d) < 359.603945904 :=
  (Signed30.Orbit.energy_bounds hd).2.trans_lt (by norm_num)

theorem minimum_ceiling {Y : Config} (hy : minimizes Y) : energy Y < 359.603945904 := by
  obtain ⟨d,hd,_⟩ := Signed30.Orbit.exists_unique_reference
  apply (hy.2 _ ((admissible_iff _).mpr hd.2.1)).trans_lt
  rw [← E_eq]
  exact ceiling hd
end T30.Orbit

theorem T30.thomson_30_of_classification
    (classify : ∀ d, Thomson30.IsReference d → ∀ Y, T30.minimizes Y → T30.stationary Y →
      T30.Congruent Y (Thomson30.X d)) : Thomson30.Statement :=
  T30.thomson_30_points ⟨Signed30.Orbit.exists_unique_reference,classify⟩
