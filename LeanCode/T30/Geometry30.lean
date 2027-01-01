module
public import T30.OrbitValues
public import T30.FourPatch
public import T30.CellLower

/-!
# The convex hull of a minimizer

`Bounds30` collects the bounds for the distances in a minimizer, and `Ready30` the properties of its convex
hull that the rest of the proof uses.
-/

@[expose] public section

/-! The composition of the geometric facts, for given geometric certificates and a given classification.
No search layout is fixed here. P6's separate condition is only needed by
the combinatorial search. The one-hull energy inequality uses P3 and P5. -/
namespace T30
open Finset Thomson30 CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

def Supports (Y : Config) (n : V) (s : ℝ) :=
  ‖n‖ = 1 ∧ ∀ z, ⟪n,Y z⟫ ≤ s

/-- P3. The four support and chord tests are explicit inputs. -/
structure Bounds30 (Y : Config) : Prop where
  sep : Separated Y
  cap : Cap Y 0.837
  exposed : ∀ i j, i ≠ j → chord Y i j ≤ 0.869 →
    ∃ (m : V) (d : ℝ), ⟪m,Y i⟫ = d ∧ ⟪m,Y j⟫ = d ∧
      ∀ z, z ≠ i → z ≠ j → ⟪m,Y z⟫ < d
  longest : ∀ n s, Supports Y n s → ∀ i j, ⟪n,Y i⟫ = s → ⟪n,Y j⟫ = s → chord Y i j < 1.0858
  side16 : ∀ n s, Supports Y n s → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ⟪n,Y i⟫ = s → ⟪n,Y j⟫ = s → ⟪n,Y k⟫ = s →
    chord Y i j < 0.868 ∨ chord Y j k < 0.868 ∨ chord Y k i < 0.868

variable {Y : Config} (A : Faceted Y)
theorem geometry_of_bounds (hy : admissible Y) (b : Bounds30 Y) (nt : A.NoThree) : Face.Geometry A := by
  refine ⟨hy,b.cap,b.sep,A.facial_of_longest hy b.cap b.sep nt
    (fun _ _ hn up => b.longest _ _ ⟨hn,up⟩),?_,?_⟩
  · intro i j e
    obtain ⟨_,t,h,hi,hj⟩ := (A.edge ..).mp e
    obtain ⟨n,s,hn,_,on,up⟩ := A.tile_plane b.cap h
    exact b.longest _ _ ⟨hn,up⟩ _ _ (on i hi) (on j hj)
  · intro i j ij short
    obtain ⟨m,d,hi,hj,lt⟩ := b.exposed i j ij short
    exact Two.edge_of_exposed hy A (by norm_num) b.cap ij hi hj lt

theorem side16_on_tiles (b : Bounds30 Y) {i j k : Label} (ht : {i,j,k} ∈ A.tiles) :
    chord Y i j < 0.868 ∨ chord Y j k < 0.868 ∨ chord Y k i < 0.868 := by
  obtain ⟨ij,ik,jk⟩ := tile_ne A ht
  obtain ⟨n,s,hn,_,on,up⟩ := A.tile_plane b.cap ht
  exact b.side16 _ _ ⟨hn,up⟩ i j k ij ik jk (on i (by simp)) (on j (by simp)) (on k (by simp))

theorem oneHull (hy : admissible Y) (b : Bounds30 Y) (nt : A.NoThree)
    (p : Face.Price) (hp : p.Valid) : p.base + ∑ t ∈ A.tiles, p.tileValue A t ≤ energy Y :=
  p.hull_bound A (geometry_of_bounds A hy b nt) hp

structure Ready30 : Prop where
  geo : Face.Geometry A
  sphere : A.atlas.Sphere
  edges : A.edges.card = 84
  tiles : A.tiles.card = 56
  nonedges : (Faceted.pairs \ A.edges).card = 351
  degrees : (∑ i, (A.neighbors i).card) = 168
  four : ∀ i, 4 ≤ (A.neighbors i).card
  independent : ∀ i j, A.Edge i j → (A.neighbors i).card = 4 → (A.neighbors j).card ≠ 4
  short : ∀ i j k, {i,j,k} ∈ A.tiles →
    chord Y i j < 0.868 ∨ chord Y j k < 0.868 ∨ chord Y k i < 0.868

theorem ready (hy : admissible Y) (b : Bounds30 Y) (nt : A.NoThree) (t : A.Test2) : Ready30 A := by
  have g := geometry_of_bounds A hy b nt
  obtain ⟨s,e,f,n,d⟩ := A.counts hy (by norm_num) b.cap g.facial
  exact ⟨g,s,e,f,n,d,A.degree_four hy b.cap nt,
    fun i j h => Faceted.independent_four hy b.cap g.facial t h,
    fun _ _ _ => side16_on_tiles A b⟩

/-- Remaining proof obligations, including the two geometric tests
and the entire downstream classification of minimizers. -/
structure Remaining30 : Prop where
  p3 : ∀ Y, minimizes Y → stationary Y → energy Y < 359.603945904 → Bounds30 Y
  three : ∀ Y, minimizes Y → stationary Y → Bounds30 Y → ∀ A : Faceted Y, A.NoThree
  test2 : ∀ Y, minimizes Y → stationary Y → Bounds30 Y →
    ∀ A : Faceted Y, Face.Geometry A → A.Test2
  classify : ∀ d, IsReference d → ∀ Y, minimizes Y → stationary Y →
    ∀ A : Faceted Y, Ready30 A → T30.Congruent Y (X d)

theorem thomson_30_from_search (h : Remaining30) : Statement := by
  apply thomson_30_of_classification
  intro d hd Y hy st
  have b := h.p3 Y hy st (Orbit.minimum_ceiling hy)
  let A := chooseFacets hy.1 (by norm_num) b.cap
  have nt := h.three Y hy st b A
  have t := h.test2 Y hy st b A (geometry_of_bounds A hy.1 b nt)
  exact h.classify d hd Y hy st A (ready A hy.1 b nt t)
end
end T30

-- The local theorem audit includes private lemmas.
