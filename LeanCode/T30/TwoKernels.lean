module
public import T30.Pilot.Wheel
public import T30.Twin.Pilot.Wheel
public import T30.Pilot.Initial
public import T30.Twin.Pilot.Initial
@[expose] public section
namespace T30.Search.Packed.Unified
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
local notation "W2" => T30.Twin.Search.Packed.Wild.Advice
def dual (a : Wild.Advice) : W2 :=
  ⟨a.route,a.stages,a.cuts,a.tape,a.lg,⟨a.cost.rates,a.cost.base,a.cost.stride⟩⟩

-- A single dispatch per block. Both branches use the same tree and advice format.
def check (t : Tables30) (b : Size30) (d : Data30) (a : Wild.Advice) :=
  if t.d8≤1 then Wild.search Wild.basic t b d a
  else T30.Twin.Search.Packed.Wild.search T30.Twin.Search.Packed.Wild.basic t b d (dual a)

def Contract (t : Tables30) (Ω : Family) (b : Size30) (d : Data30) (a : Wild.Advice) :=
  if t.d8≤1 then Atlas t Ω ∧ Pilot.Due t Ω (Pilot.offer b d a 0 [])
  else T30.Twin.Search.Packed.Atlas t Ω ∧ T30.Twin.Search.Packed.Pilot.Due t Ω
    (T30.Twin.Search.Packed.Pilot.offer b d (dual a) 0 [])

def Root (t : Tables30) (Ω : Family) (x : Nat) :=
  if t.d8≤1 then Models t Ω (rawRow x)
  else T30.Twin.Search.Packed.Models t Ω (T30.Twin.Search.Packed.rawRow x)

variable {t : Tables30} {Ω : Family} {b : Size30} {d : Data30} {a : Wild.Advice}

theorem searchExclusion (contract : Contract t Ω b d a)
    (header : ReadyHeader d.root) (ok : check t b d a=0) :
    ¬Root t Ω d.root := by
  by_cases k : t.d8≤1
  · rw [Contract,if_pos k] at contract
    rw [check,if_pos k] at ok
    rw [Root,if_pos k]
    exact Wild.searchExclusion (b:=b) (d:=d) (a:=a) (m:=Wild.basic) contract.1
      (fun T v p q => ⟨(contract.2 T v p q).1,(contract.2 T v p q).2.1⟩)
      (fun T v p q => (contract.2 T v p q).2.2) header ok
  · rw [Contract,if_neg k] at contract
    rw [check,if_neg k] at ok
    rw [Root,if_neg k]
    exact T30.Twin.Search.Packed.Wild.searchExclusion (b:=b) (d:=d) (a:=dual a)
      (m:=T30.Twin.Search.Packed.Wild.basic) contract.1
      (fun T v p q => ⟨(contract.2 T v p q).1,(contract.2 T v p q).2.1⟩)
      (fun T v p q => (contract.2 T v p q).2.2) header ok

-- Split checker for a block with seams and a list of terminal embeddings.
def first (t : Tables30) (b : Size30) (d : Data30) (a : Wild.Advice)
    (z code : Nat) (l : List Pilot.Ticket) :=
  if t.d8≤1 then Pilot.first t b d a z code l
  else T30.Twin.Search.Packed.Pilot.first t b d (dual a) z code l
def second (t : Tables30) (b : Size30) (d : Data30) (a : Wild.Advice)
    (z : Nat) (l : List Pilot.Ticket) :=
  if t.d8≤1 then Pilot.second t b d a z l
  else T30.Twin.Search.Packed.Pilot.second t b d (dual a) z l
def Links (t : Tables30) (Ω : Family) (a : Wild.Advice) (code : Nat) (l : List Pilot.Ticket) :=
  if t.d8≤1 then ∀ e∈l, Pilot.discharge t Ω a.cuts code e
  else ∀ e∈l, T30.Twin.Search.Packed.Pilot.discharge t Ω a.cuts code e

theorem accepted {z code : Nat} {l : List Pilot.Ticket} (contract : Contract t Ω b d a)
    (header : ReadyHeader d.root)
    (left : first t b d a z code l=0) (right : second t b d a z l=0)
    (links : Links t Ω a code l) : ¬Root t Ω d.root := by
  by_cases k : t.d8≤1
  · simp only [first,second,Contract,Root,Links,if_pos k] at *
    exact Pilot.accepted t b d a z code l header left right contract.1 contract.2 links
  · simp only [first,second,Contract,Root,Links,if_neg k] at *
    exact T30.Twin.Search.Packed.Pilot.accepted t b d (dual a) z code l header
      left right contract.1 contract.2 links

end
end T30.Search.Packed.Unified
