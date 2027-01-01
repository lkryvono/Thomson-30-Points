module
public import T30.QuadBands

@[expose] public section

namespace T30.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def batch (d : Kind) (a b : Band) (ts : List Tree) :=
  walk (checkBand qp d a b) bands ts
def BatchOK (d : Kind) (a b : Band) := ∀ c ∈ bands, ∃ t, checkBand qp d a b c t = true
theorem batch_sound {d : Kind} {a b : Band} {l : List Tree}
    (h : batch d a b l = true) : BatchOK d a b :=
  fun _ hc => walk_sound (f:=checkBand qp d a b) h hc
def AxisOK (a : Band) := ∀ s : Style, valid (style qp.nu a s).kernel a.x (s.axis a) = true
theorem axis_sound {a : Band} (p : valid normalH a.x a.axis = true)
    (m : valid mixed a.x a.mixed = true) (b : valid yellow a.x a.yellow = true) :
    AxisOK a := by
  intro s
  cases s <;> first | exact p | exact m | exact b
theorem on_bands (p : Band → Prop)
    (h0 : p band0)
    (h1 : p band1)
    (h2 : p band2)
    (h3 : p band3)
    (h4 : p band4)
    (h5 : p band5)
    (h6 : p band6)
    (h7 : p band7)
    (h8 : p band8)
    (h9 : p band9)
    (h10 : p band10)
    : ∀ a ∈ bands, p a := by
  intro a ha
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10

theorem of_batches (h : ∀ a ∈ bands, AxisOK a)
    (c : Covered kind0) (d : Covered kind1) (e : Covered kind2) (f : Covered kind3) :
    Proof := ⟨h,c,d,e,f⟩
end T30.Quad
