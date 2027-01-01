module
public import T30.Certificates.Maps30.Class.C0_0_0
public import T30.Certificates.Maps30.Class.C0_0_1
public import T30.Certificates.Maps30.Class.C0_1_0
public import T30.Certificates.Maps30.Class.C0_1_1
public import T30.Certificates.Maps30.Class.C0_2_0
public import T30.Certificates.Maps30.Class.C0_3_0
public import T30.Certificates.Maps30.Class.C0_4_0
public import T30.Certificates.Maps30.Class.C1_0_0
public import T30.Certificates.Maps30.Class.C1_0_1
public import T30.Certificates.Maps30.Class.C1_1_0
public import T30.Certificates.Maps30.Class.C1_1_1
public import T30.Certificates.Maps30.Class.C1_2_0
public import T30.Certificates.Maps30.Class.C1_2_1
public import T30.Certificates.Maps30.Class.C1_3_0
public import T30.Certificates.Maps30.Class.C1_4_0
public import T30.Certificates.Maps30.Class.C2_0_0
public import T30.Certificates.Maps30.Class.C2_0_1
public import T30.Certificates.Maps30.Class.C2_1_0
public import T30.Certificates.Maps30.Class.C2_1_1
public import T30.Certificates.Maps30.Class.C2_2_0
public import T30.Certificates.Maps30.Class.C2_2_1
public import T30.Certificates.Maps30.Class.C2_3_0
public import T30.Certificates.Maps30.Class.C2_4_0
public import T30.Certificates.Maps30.Class.C2_5_0
public import T30.Certificates.Maps30.Class.C3_0_0
public import T30.Certificates.Maps30.Class.C3_1_0
public import T30.Certificates.Maps30.Class.C3_2_0
public import T30.Certificates.Maps30.Class.C3_2_1
public import T30.Certificates.Maps30.Class.C3_3_0
public import T30.Certificates.Maps30.Class.C3_4_0
public import T30.Certificates.Maps30.Class.C3_5_0
public import T30.Certificates.Maps30.Class.C4_3_0
/-!
# All classes of the search

`classes`: the lists of triangulations that the search leaves, one for every class. `fates`: each of them has a certificate.
-/
@[expose] public section
set_option maxRecDepth 20000
namespace Maps30
def classes : List (List Nat) := [
  Maps30.L.C0_0_0.maps,
  Maps30.L.C0_0_1.maps,
  Maps30.L.C0_1_0.maps,
  Maps30.L.C0_1_1.maps,
  Maps30.L.C0_2_0.maps,
  Maps30.L.C0_3_0.maps,
  Maps30.L.C0_4_0.maps,
  Maps30.L.C1_0_0.maps,
  Maps30.L.C1_0_1.maps,
  Maps30.L.C1_1_0.maps,
  Maps30.L.C1_1_1.maps,
  Maps30.L.C1_2_0.maps,
  Maps30.L.C1_2_1.maps,
  Maps30.L.C1_3_0.maps,
  Maps30.L.C1_4_0.maps,
  Maps30.L.C2_0_0.maps,
  Maps30.L.C2_0_1.maps,
  Maps30.L.C2_1_0.maps,
  Maps30.L.C2_1_1.maps,
  Maps30.L.C2_2_0.maps,
  Maps30.L.C2_2_1.maps,
  Maps30.L.C2_3_0.maps,
  Maps30.L.C2_4_0.maps,
  Maps30.L.C2_5_0.maps,
  Maps30.L.C3_0_0.maps,
  Maps30.L.C3_1_0.maps,
  Maps30.L.C3_2_0.maps,
  Maps30.L.C3_2_1.maps,
  Maps30.L.C3_3_0.maps,
  Maps30.L.C3_4_0.maps,
  Maps30.L.C3_5_0.maps,
  Maps30.L.C4_3_0.maps,
  []]
theorem none : ∀ l ∈ ([] : List (List Nat)), ∀ s ∈ l, Fate s := fun _ h => absurd h List.not_mem_nil
theorem more {l : List Nat} {ls : List (List Nat)} (h : ∀ s ∈ l, Fate s) (t : ∀ l ∈ ls, ∀ s ∈ l, Fate s) :
    ∀ m ∈ l :: ls, ∀ s ∈ m, Fate s := by
  intro m e
  rcases List.mem_cons.mp e with rfl|e
  · exact h
  · exact t m e
theorem fates : ∀ l ∈ classes, ∀ s ∈ l, Fate s :=
  more C0_0_0.fate <|
  more C0_0_1.fate <|
  more C0_1_0.fate <|
  more C0_1_1.fate <|
  more C0_2_0.fate <|
  more C0_3_0.fate <|
  more C0_4_0.fate <|
  more C1_0_0.fate <|
  more C1_0_1.fate <|
  more C1_1_0.fate <|
  more C1_1_1.fate <|
  more C1_2_0.fate <|
  more C1_2_1.fate <|
  more C1_3_0.fate <|
  more C1_4_0.fate <|
  more C2_0_0.fate <|
  more C2_0_1.fate <|
  more C2_1_0.fate <|
  more C2_1_1.fate <|
  more C2_2_0.fate <|
  more C2_2_1.fate <|
  more C2_3_0.fate <|
  more C2_4_0.fate <|
  more C2_5_0.fate <|
  more C3_0_0.fate <|
  more C3_1_0.fate <|
  more C3_2_0.fate <|
  more C3_2_1.fate <|
  more C3_3_0.fate <|
  more C3_4_0.fate <|
  more C3_5_0.fate <|
  more C4_3_0.fate <| more nil none
theorem C0_0_0.mem : Maps30.L.C0_0_0.maps ∈ classes := List.mem_of_getElem? (i := 0) rfl
theorem C0_0_1.mem : Maps30.L.C0_0_1.maps ∈ classes := List.mem_of_getElem? (i := 1) rfl
theorem C0_1_0.mem : Maps30.L.C0_1_0.maps ∈ classes := List.mem_of_getElem? (i := 2) rfl
theorem C0_1_1.mem : Maps30.L.C0_1_1.maps ∈ classes := List.mem_of_getElem? (i := 3) rfl
theorem C0_2_0.mem : Maps30.L.C0_2_0.maps ∈ classes := List.mem_of_getElem? (i := 4) rfl
theorem C0_3_0.mem : Maps30.L.C0_3_0.maps ∈ classes := List.mem_of_getElem? (i := 5) rfl
theorem C0_4_0.mem : Maps30.L.C0_4_0.maps ∈ classes := List.mem_of_getElem? (i := 6) rfl
theorem C1_0_0.mem : Maps30.L.C1_0_0.maps ∈ classes := List.mem_of_getElem? (i := 7) rfl
theorem C1_0_1.mem : Maps30.L.C1_0_1.maps ∈ classes := List.mem_of_getElem? (i := 8) rfl
theorem C1_1_0.mem : Maps30.L.C1_1_0.maps ∈ classes := List.mem_of_getElem? (i := 9) rfl
theorem C1_1_1.mem : Maps30.L.C1_1_1.maps ∈ classes := List.mem_of_getElem? (i := 10) rfl
theorem C1_2_0.mem : Maps30.L.C1_2_0.maps ∈ classes := List.mem_of_getElem? (i := 11) rfl
theorem C1_2_1.mem : Maps30.L.C1_2_1.maps ∈ classes := List.mem_of_getElem? (i := 12) rfl
theorem C1_3_0.mem : Maps30.L.C1_3_0.maps ∈ classes := List.mem_of_getElem? (i := 13) rfl
theorem C1_4_0.mem : Maps30.L.C1_4_0.maps ∈ classes := List.mem_of_getElem? (i := 14) rfl
theorem C2_0_0.mem : Maps30.L.C2_0_0.maps ∈ classes := List.mem_of_getElem? (i := 15) rfl
theorem C2_0_1.mem : Maps30.L.C2_0_1.maps ∈ classes := List.mem_of_getElem? (i := 16) rfl
theorem C2_1_0.mem : Maps30.L.C2_1_0.maps ∈ classes := List.mem_of_getElem? (i := 17) rfl
theorem C2_1_1.mem : Maps30.L.C2_1_1.maps ∈ classes := List.mem_of_getElem? (i := 18) rfl
theorem C2_2_0.mem : Maps30.L.C2_2_0.maps ∈ classes := List.mem_of_getElem? (i := 19) rfl
theorem C2_2_1.mem : Maps30.L.C2_2_1.maps ∈ classes := List.mem_of_getElem? (i := 20) rfl
theorem C2_3_0.mem : Maps30.L.C2_3_0.maps ∈ classes := List.mem_of_getElem? (i := 21) rfl
theorem C2_4_0.mem : Maps30.L.C2_4_0.maps ∈ classes := List.mem_of_getElem? (i := 22) rfl
theorem C2_5_0.mem : Maps30.L.C2_5_0.maps ∈ classes := List.mem_of_getElem? (i := 23) rfl
theorem C3_0_0.mem : Maps30.L.C3_0_0.maps ∈ classes := List.mem_of_getElem? (i := 24) rfl
theorem C3_1_0.mem : Maps30.L.C3_1_0.maps ∈ classes := List.mem_of_getElem? (i := 25) rfl
theorem C3_2_0.mem : Maps30.L.C3_2_0.maps ∈ classes := List.mem_of_getElem? (i := 26) rfl
theorem C3_2_1.mem : Maps30.L.C3_2_1.maps ∈ classes := List.mem_of_getElem? (i := 27) rfl
theorem C3_3_0.mem : Maps30.L.C3_3_0.maps ∈ classes := List.mem_of_getElem? (i := 28) rfl
theorem C3_4_0.mem : Maps30.L.C3_4_0.maps ∈ classes := List.mem_of_getElem? (i := 29) rfl
theorem C3_5_0.mem : Maps30.L.C3_5_0.maps ∈ classes := List.mem_of_getElem? (i := 30) rfl
theorem C4_3_0.mem : Maps30.L.C4_3_0.maps ∈ classes := List.mem_of_getElem? (i := 31) rfl
end Maps30
