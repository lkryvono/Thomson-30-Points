module
public import T30.QuadConclude
public import T30.QuadDone
public import T30.Bounds
public import T30.OrbitValues

@[expose] public section
namespace T30
open CaseGeometry

theorem test2_30 {Y : Config} (hy : minimizes Y) (A : Faceted Y)
    (g : Face.Geometry A) : A.Test2 := by
  have hu : energy Y ≤ Two.U := (Orbit.minimum_ceiling hy).le.trans (by norm_num [Two.U])
  letI : Quad.ShortSides A := ⟨fun _ _ _ => side16_on_tiles A (bounds_of_ceiling hy hu)⟩
  exact Quad.test2_of Quad.proof30 hu g
end T30

-- The local theorem audit includes private lemmas.
