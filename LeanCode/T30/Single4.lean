module
public import T30.Endpoint4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T30.One
open Cert CaseGeometry
noncomputable section

variable {q : B4.Pack} {Y : Config} {A : Faceted Y}
theorem energy_of_tests (hg : Ready30 A) (code : HasCode A q.r.d) (pt : PairTest A)
    (test : Lane.FaceTests q Y) (box : Box Y q.r.d) (ok : B4.check q = true) :
    359.603945904 - ((q.r.d.mu:ℝ)/scale * (q.r.d.T/scale - Ball.Cert.Packed.dist q.r.d.C Y)) < energy Y :=
  check_energy hg code pt (Lane.cell_rule ok test) box ok

end
end T30.One
