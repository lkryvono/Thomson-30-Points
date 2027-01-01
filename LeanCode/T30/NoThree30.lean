module
public import T30.TriCert
public import T30.TriJoin
public import T30.TriData30

@[expose] public section
namespace T30
open CaseGeometry

theorem noThree30 {Y : Config} (hy : minimizes Y) (b : Bounds30 Y) (A : Faceted Y) : A.NoThree :=
  Fan.noThree_of (Two.triCert_of Two.tri30_ok) hy.1
    (by unfold Two.U; linarith [Orbit.minimum_ceiling hy]) b A
end T30

-- The local theorem audit includes private lemmas.
