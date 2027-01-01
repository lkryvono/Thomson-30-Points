module
public import T30.Bounds
public import T30.NoThree30
public import T30.Test2

@[expose] public section

/-! All geometry fields discharged. The final ledger must still identify the
reference orbit on every surviving hull. -/
namespace T30
open Thomson30 CaseGeometry

theorem from_classify
    (classify : ∀ d, IsReference d → ∀ Y, minimizes Y → stationary Y →
      ∀ A : Faceted Y, Ready30 A → T30.Congruent Y (X d)) : Statement :=
  thomson_30_from_search {
    p3 := p3
    three := fun _ h _ b A => noThree30 h b A
    test2 := fun _ h _ _ A g => test2_30 h A g
    classify := classify
  }
end T30

-- The local theorem audit includes private lemmas.
