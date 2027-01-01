module
meta import T30Reader
public import T30.Twin.GeoPaint

@[expose] public section
open T30.Search T30.Search.Surface
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T30.Twin.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

def fanLetter (n : ℕ) (w : List ℕ) (j : ℕ) := (n::w)[j]?.getD 0

def fanColumn (n : ℕ) (w : List ℕ) (k j : ℕ) : Bool :=
  if k=30 then decide (fanLetter n w j=8)
  else if k<31 then decide ((k=0 ∧ 0 < j ∧ j ≤ n) ∨ ((0<k ∧ k ≤ n) ∧ j=0) ∨
    ((0 < j ∧ j ≤ n) ∧ k=succV n j))
  else if k<35 then decide (k=31 ∧ 0 < j ∧ j ≤ n)
  else if k<39 then decide (fanLetter n w j=k-31)
  else false

def fanHeader (n : ℕ) (w : List ℕ) : Row := fun c j => fanColumn n w (idx c) j.val

variable {A : Hull27.Atlas} {t : Tables30} {T : Target}
  {σ : Chart} {seed : Hull27.Label} {n i j g : ℕ} {u : ℕ → Hull27.Label} {w : List ℕ}

theorem colTest (c : Col) :
    test (fanHeader n w c) j ↔ j<32 ∧ fanColumn n w (idx c) j=true :=
  ⟨fun ⟨h,z⟩ => ⟨h,z⟩,fun ⟨h,z⟩ => ⟨h,z⟩⟩

theorem dartTest (hi : i<30) (hj : j<31) :
    test (fanHeader n w (qCol i)) j ↔ wheelDart n i j := by
  have E : ∀ i : Fin 30, idx (qCol i.val)=i.val := by decide +kernel
  rw [colTest,and_iff_right (by omega : j<32),show idx (qCol i)=i from E ⟨i,hi⟩,
    fanColumn,if_neg (by omega : ¬i=30),if_pos (by omega : i<31),decide_eq_true_iff]
  rfl

theorem rimTest (hi : i<4) (hj : j<31) :
    test (fanHeader n w (holeCol i)) j ↔ wheelHole n i j := by
  have E : ∀ i : Fin 4, idx (holeCol i.val)=31+i.val := by decide +kernel
  rw [colTest,and_iff_right (by omega : j<32),show idx (holeCol i)=31+i from E ⟨i,hi⟩,
    fanColumn,if_neg (by omega),if_neg (by omega),if_pos (by omega),decide_eq_true_iff]
  unfold wheelHole WheelV
  omega

theorem degreeTest (lo : 4 ≤ g) (high : g ≤ 8) :
    labelBit t (fanHeader n w) j g ↔ j<32 ∧ fanLetter n w j=g := by
  have E : g=4 ∨ g=5 ∨ g=6 ∨ g=7 ∨ g=8 := by omega
  rcases E with rfl|rfl|rfl|rfl|rfl <;>
    simp [labelBit,colTest,idx,fanColumn] <;> exact fun _ => decide_eq_true_iff

theorem capBlank (n : ℕ) (w : List ℕ) (j : ℕ) : ¬test (fanHeader n w .cap6) j := by
  simp [colTest,idx,fanColumn]

namespace Numbered
variable (q : Numbered A seed n σ u) (G : Ground A t)
include q G

theorem letter (j : ℕ) :
    fanLetter n (degreeWord A n u) j = initialLab (G.target σ) n j := by
  rw [fanLetter,q.wordEq G,initialLab]
  split
  next hj => exact ranked _ hj
  next hj => simp [List.getElem?_eq_none (show (List.range (n+1)).length  ≤  j by simpa using Nat.le_of_not_gt hj)]

theorem enc (_ : t.d8=1 → n=8) :
    Encoded t (fanHeader n (degreeWord A n u)) (initial (G.target σ) t n) := by
  have hi := (q.bounds G).2
  have p := q.initialProper G
  have m := q.paint G (G.target σ) t
  refine ⟨?_,m.visible,?_,?_,fun _ _ => rfl,?_,fun _ => Iff.rfl,m.counted⟩
  · intro i j
    change wheelDart n i j ↔ _
    constructor
    · intro d
      have z := wheelDom d
      exact ⟨by omega,by omega,by omega,(dartTest (by omega) (by omega)).mpr d⟩
    · rintro ⟨_,v,u,d⟩
      exact (dartTest u v).mp d
  · intro i j
    change wheelHole n i j ↔ _
    constructor
    · intro d
      have := d.2.2
      have := d.1
      exact ⟨by omega,by omega,(rimTest (by omega) (by omega)).mpr d⟩
    · rintro ⟨u,v,d⟩
      exact (rimTest u v).mp d
  · intro i g nz
    change initialLab (G.target σ) n i=g ↔ _
    by_cases small : 4 ≤ g ∧ g ≤ 8
    · rw [degreeTest small.1 small.2,q.letter G]
      refine ⟨fun h => ⟨?_,h⟩,And.right⟩
      have bound : i<n+1 := p.occ i (fun v => nz (h.symm.trans v))
      omega
    · apply iff_of_false _ (outsideLabel small)
      intro h
      have bound : i<n+1 := p.occ i (fun v => nz (h.symm.trans v))
      rw [initialLab,if_pos bound] at h
      exact small (h ▸ (G.target σ).degrees i (by omega))
  · intro j low no
    change j<n+1 at low
    change initialLab (G.target σ) n j=0 at no
    rw [initialLab,if_pos low] at no
    have := ((G.target σ).degrees j (by omega)).1
    omega

end Numbered
end
end T30.Twin.Search.Surface
