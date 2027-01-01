module
public import T30.Twin.Pilot.Wheel
public import T30.R6.ActualRun
public import T30.Twin.GeoDead
public import T30.QLegacy
public import T30.Scan30.DoubleLaw

/-!
# From the search in a class to a labelled hull

`closed`: the search over all rows of degrees around the centre (`Batch.Result`) is applied to the hull of a
minimizer whose numbers of degrees are those of the class. The hull is one of the listed triangulations.
Copy of `T30.ClassEnd` for at most two vertices of degree 8.
-/

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
noncomputable section
namespace T30.Twin.Search.Surface
open T30.Search CaseGeometry Assembly T30.Twin.Search.Packed T30.Twin.Search.Packed.Pilot

theorem words_range {w : List ℕ} {n : ℕ} (h : w∈words n) :
    w.length=n ∧ ∀ g∈w, g∈[4,5,6,7,8] := by
  induction n generalizing w with
  | zero =>
    simp only [words,List.mem_singleton] at h
    subst w
    simp
  | succ n ih =>
    rw [words,List.mem_flatMap] at h
    obtain ⟨x,hx,p⟩ := h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp p
    obtain ⟨e,u⟩ := ih hv
    exact ⟨by simp [e],fun g hg => (List.mem_cons.mp hg).elim (fun eq => eq.symm ▸ hx) (u g)⟩

theorem headerSame (n : ℕ) (w : List ℕ) : rawRow (Wheel.header n w)=fanHeader n w := by
  funext c j
  have eq (i : ℕ) : Wheel.column n w i j.val=fanColumn n w i j.val := by
    unfold Wheel.column Wheel.plane fanColumn
    by_cases e : i=30
    · rw [if_pos e,if_pos e]
      rfl
    by_cases h : i<31
    · rw [if_neg e,if_neg e,if_pos (show i<35 by omega),if_pos h,if_pos h]
      rfl
    · rw [if_neg e,if_neg e,if_neg h,if_neg h]
      rfl
  by_cases u : c=Col.lane
  · subst c;rfl
  have lo : idx c < 40 := by cases c <;> first | decide | contradiction
  have val : rawRow (Wheel.header n w) c j =
      (Wheel.header n w).testBit (32*idx c+j.val) := by cases c <;> first | rfl | contradiction
  exact val.trans ((Wheel.headerAt n w _ _ lo j.isLt).trans (eq _))

variable {Y : Config} (A : Faceted Y)

/-- The prices of the stars that the search in this class uses. -/
def StarPrices (t : Tables30) (book : Batch.Shelf) (initial : P.Entry → Prop) :=
  ∃ (charge : T30.Label → ℕ) (p : P.Entry), initial p ∧
  ∀ M, Run.Orient A M → ∀ g : Ground M t, ∀ seed, Favorable M (center t) charge seed →
    ∀ u, (∀ σ, Numbered M seed (center t) σ u → P.PriceOK (Star.allows t (g.target σ)) p) ∧
      book (Pilot.P13 t (Pinned g seed (center t) u))

/-- The prices of the faces that the search in this class uses. -/
def FacePrices (t : Tables30) (book : Batch.Shelf) :=
  ∀ M, Run.Orient A M → ∀ g : Ground M t, ∀ seed u, book (Pilot.P16 t (Pinned g seed (center t) u))

variable {A} {t : Tables30} {codes : List ℕ}

theorem closed {b : Batch.Bills} (res : Batch.Result t (center t) codes b)
    (a : Actual A) (few : (Assembly.eight A).card ≤ 2) (eq : classOf A.atlas=t)
    (stars : StarPrices A t b.book b.fees) (faces : FacePrices A t b.book) :
    ∃ (code : ℕ) (σ : Labels.Numbering), code ∈ codes ∧ Labels.Realizes A σ code := by
  classical
  obtain ⟨charge,p,ini,cost⟩ := stars
  have fresh := favorableWheel a.ready a.max few charge
  rw [eq] at fresh
  obtain ⟨seed,M,u,ori,cheap,mem,g,T,v,om,proper,enc,cap⟩ := fresh
  have turns : Turning t (Pinned g seed (center t) u) := by
    rintro T v ⟨σ,rfl,_⟩ _
    exact rotation g σ
  obtain ⟨start,book⟩ := cost M ori g seed cheap u
  obtain ⟨σ,rfl,q,vis,paint,rings⟩ := om
  obtain ⟨inWords,ok⟩ := List.mem_filter.mp mem
  rw [Bool.and_eq_true] at ok
  obtain ⟨len,range⟩ := words_range inWords
  have key : Wheel.key (degreeWord M (center t) u)=
      Star.numeral (fun j => (g.target σ).deg (j+1)-3) (center t) := by
    have e : degreeWord M (center t) u=ranks (center t) (fun j => (g.target σ).deg (j+1)) := by
      unfold degreeWord ranks
      refine List.map_congr_left fun j hj => ?_
      change _=(M.nbr (pt σ (j+1))).card
      rw [q.labels j (List.mem_range.mp hj)]
    change rootKey _=_
    rw [e]
    exact digits _ _
  obtain ⟨T',v',h,w,om',inC,sh,li,sub⟩ := res (g.pinned seed (center t) u) turns book
    (faces M ori g seed u) ini (degreeWord M (center t) u) (g.target σ) v
    ⟨len,range,ok.1,ok.2,⟨σ,rfl,q,vis,paint,rings⟩,proper,by rw [headerSame];exact enc,
      by rw [headerSame];exact cap,q.centerDeg g,_,q.clockwise g,key⟩ (start σ q)
  obtain ⟨ρ,rfl,_⟩ := om'
  rw [Exit6.shape_eq] at sh
  rw [Exit6.light_eq] at li
  obtain ⟨τ,l⟩ := Exit.pictured a.ready ρ li sh (by
    intro i j hi hj dart
    have d : M.edge (pt ρ i) (pt ρ j) := (sub i j hi hj dart).2.2
    have z : A.atlas.edge (pt ρ i) (pt ρ j) := by
      rcases ori with rfl|rfl <;> exact d
    unfold CaseGeometry.Faceted.Edge
    rw [← A.atlas_edges]
    exact decide_eq_true z)
  exact ⟨h.code,τ,inC,l⟩

/-- A class whose list is empty does not occur. -/
theorem excluded {b : Batch.Bills} (res : Batch.Result t (center t) [] b)
    (a : Actual A) (few : (Assembly.eight A).card ≤ 2)
    (stars : StarPrices A t b.book b.fees) (faces : FacePrices A t b.book) : classOf A.atlas≠t := by
  intro eq
  obtain ⟨_,_,m,_⟩ := closed res a few eq stars faces
  exact List.not_mem_nil m
end T30.Twin.Search.Surface
end
