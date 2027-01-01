module
public import T30.Patch16
public import T30.FastBridge16
public import T30.Batch16

@[expose] public section
namespace G16.Trial.Program
open T30 T30.Axes T30.Labels
noncomputable section
/- The public data are the mode, grid, two signed tables and one
catalogue of 1D pieces. All tree and point data disappear at the join. -/
variable (s : G16.Trial.Program) (c : T30.Axes.Source)
def stock : T30.Trial.Stock := ⟨s.g.translate,s.W,s.T⟩
def rails := T30.Trial.All (fun u =>
  T30.Axes.Segment.ok c s.f s.g.translate s.W (s.pool u).translate) 0 s.dim

def Certified := c.certified = true ∧ s.rails c ∧ s.g.translate.ok = true ∧
  T30.Lanes.keys s.f (T30.Lanes.size s.f) s.T = true
theorem patch {a n : ℕ} (p : s.Patch a n) (h : s.Certified c) :
    s.stock.Patch c s.f a n :=
  fun i l u => Fast.slab (p i l u) c h.1 h.2.1
theorem complete (p : s.Full) (h : s.Certified c) : s.stock.Complete c s.f :=
  T30.Trial.Stock.Patch.full h.2.2.1 h.2.2.2 (s.patch c p h)

end
end G16.Trial.Program
