module
public import T30.Maps30.Join
public import T30.Certificates.BoxInventory.BoxInventory

/-!
# The list `kept` is the list of the boxes

`keys`: a book of boxes whose triangulations are those of `T30.BoxInventory` contains every triangulation of the
search that the label table does not exclude.
-/

@[expose] public section
noncomputable section
namespace Maps30
open T30 T30.Assembly.Production
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem kept_eq : kept = singleCodes ++ branchCodes := by decide +kernel

theorem keys {book : List ℕ} (h : book = singleCodes ++ branchCodes) : ∀ s ∈ kept, s ∈ book := by
  rw [h,← kept_eq]
  exact fun _ m => m

end Maps30
end
end
