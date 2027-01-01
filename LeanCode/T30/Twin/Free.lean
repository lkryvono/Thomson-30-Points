module
public import T30.Twin.ClassEnd

/-!
# Searches without prices of stars

If no offer of a class carries prices of stars, then the search needs the prices of the faces only.
-/

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
noncomputable section
namespace T30.Twin.Search.Surface
open T30.Search CaseGeometry Assembly T30.Twin.Search.Packed T30.Twin.Search.Packed.Pilot

variable {Y : Config} {A : Faceted Y} {t : Tables30}

theorem nothing {allows : P.PartialKey} {p : P.Entry} (no : ∀ k v, ¬p k v) : P.PriceOK allows p := by
  intro lane _ cs _ _ q f h
  have e : cs = [] := List.eq_nil_iff_forall_not_mem.mpr fun c m => no _ _ (h c m).2
  simp [e]

theorem free {Ω : Family} {o : Offer} (h : o.nstars = 0) : P13 t Ω o := by
  intro T v _ _
  refine nothing fun k f z => ?_
  obtain ⟨j,low,_⟩ := z
  change j < o.nstars at low
  omega

theorem freePrices {b : Batch.Bills}
    (mono : ∀ f g : Request, (∀ o, f o → g o) → b.book f → b.book g)
    (none : b.book fun o => o.nstars = 0) (fees : b.fees fun _ _ => False) : StarPrices A t b.book b.fees :=
  ⟨fun _ => 0,_,fees,fun _ _ _ _ _ _ => ⟨fun _ _ => nothing fun _ _ h => h,
    mono _ _ (fun _ z => free z) none⟩⟩

/-- A class with an empty list, searched without prices of stars, does not occur. -/
theorem excluded_free {b : Batch.Bills} (res : Batch.Result t (center t) [] b) (a : Actual A)
    (mono : ∀ f g : Request, (∀ o, f o → g o) → b.book f → b.book g)
    (none : b.book fun o => o.nstars = 0) (fees : b.fees fun _ _ => False)
    (faces : FacePrices A t b.book) : classOf A.atlas ≠ t :=
  excluded res a a.eight (freePrices mono none fees) faces
end T30.Twin.Search.Surface
end
