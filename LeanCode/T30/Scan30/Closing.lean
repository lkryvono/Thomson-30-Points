module
public import T30.ClassEnd
public import T30.Twin.Free
public import T30.Count15
public import T30.Scan30.SingleEnd
public import T30.Scan30.DoubleEnd
public import T30.Certificates.Single.Single0Need
public import T30.Certificates.Single.Single1Need
public import T30.Certificates.Single.Single2Need
public import T30.Certificates.Double.Double0Need
public import T30.Certificates.Double.Double1Need
public import T30.Certificates.Double.Double2Need
public import T30.Certificates.Gauge.Gauge30G0All
public import T30.Certificates.Gauge.Gauge30G1All
public import T30.Certificates.Gauge.Gauge30G2All

/-!
# From the search of a class to the hull of a minimizer

`Ends codes z`: the hull of a minimizer whose numbers of degrees have the index `z` is one of the triangulations of the
list `codes`. The theorems `one0`, `one1`, `one2` (at most one vertex of degree 8) and `two0`, `two1`, `two2` (two) get
this from the finished search of the class with the gauge 0, 1, 2 of the face table.
-/

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
open Finset T30 T30.Assembly T30.CaseGeometry T30.Search T30.Census
namespace T30.Closing
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/-- The class with the index `z`. -/
def decode (z : ℕ) : Tables30 := Packed.Pilot.Batch.profile (z%32) (z/32%32) (z/1024)

theorem arithmetic (a b c d e : ℕ) (u : a+b+c+d+e=30) (w : b+2*a=12+d+2*e) (hd : d<32) :
    let k := code a d e
    k%32=a ∧ k/32%32=d ∧ k/1024=e ∧ decode k=⟨a,b,c,d,e⟩ := by
  dsimp only [code,decode,Packed.Pilot.Batch.profile]
  have ab : (a + 32*d + 1024*e)/32 = d + 32*e := by omega
  rw [ab, show (d+32*e)%32=d by omega, show (a+32*d+1024*e)/1024=e by omega, show (a+32*d+1024*e)%32=a by omega]
  refine ⟨rfl,rfl,rfl,?_⟩
  congr 1 <;> omega

variable {Y : Config} {A : Faceted Y}

theorem atDegree (a : Actual A) (q : ℕ) : n A q = Search.Surface.count A.atlas (q+4) := by
  change (∑ i, Census.one q (color A i)) = _
  unfold T30.Search.Surface.count
  conv_rhs => rw [← Nat.mul_one (Finset.card _),← Finset.sum_const_nat (f:=fun _ => 1) (by intros; rfl),Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  rw [A.nbr_eq]
  have low : 4 ≤ deg A i := a.ready.four i
  change Census.one q (deg A i-4) = if deg A i=q+4 then 1 else 0
  unfold Census.one
  split_ifs <;> omega

theorem profile (a : Actual A) :
    index A%32 = n A 0 ∧ index A/32%32 = n A 3 ∧ index A/1024 = n A 4 ∧
    decode (index A) = Search.Surface.classOf A.atlas := by
  have c := Census.counts a.ready a.max
  have v := arithmetic _ _ _ _ _ c.1 (Census.complete a.ready a.max a.eight).2.1 (by omega)
  refine ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.trans ?_⟩
  exact congrArg (fun (t : Tables30) => t) (by
    unfold Search.Surface.classOf
    exact congrArg (fun (t : Tables30) => t)
      (by rw [atDegree a 0,atDegree a 1,atDegree a 2,atDegree a 3,atDegree a 4]))

/-- The prices of the faces are a contract on the energy. -/
def Valid := ∃ p u, (Fold30.scheme p u).Valid

def Ends (codes : List ℕ) (z : ℕ) : Prop :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → index A=z →
    ∃ (c : ℕ) (σ : Labels.Numbering), c ∈ codes ∧ Labels.Realizes A σ c

section Single
open T30.Search.Surface T30.Search.Packed T30.Search.Packed.Pilot T30.Search.Packed.Pilot.Batch

theorem stars {t : Tables30} {c : Offer → Prop} : StarPrices A t (fair c).book (fair c).fees :=
  ⟨fun _ => 0,fun _ _ => False,trivial,fun _ _ _ _ _ _ => ⟨fun _ _ => nothing fun _ _ h => h,
    fun _ z _ => free z⟩⟩

theorem finishOne {codes : List ℕ} {z : ℕ} {c : Offer → Prop}
    (r : Result (decode z) (center (decode z)) codes (fair c)) (few : z/1024≤1)
    (faces : ∀ {Y : Config} {A : Faceted Y}, Actual A → FacePrices A (decode z) (fair c).book) : Ends codes z := by
  intro Y A a e
  have p := profile a
  rw [e] at p
  exact closed r a (by rw [←eight_count,←p.2.2.1];exact few) p.2.2.2.symm stars (faces a)

theorem one0 (v : Valid) {codes : List ℕ} {z : ℕ}
    (r : Result (decode z) (center (decode z)) codes (fair (chk0 (decode z)))) (few : z/1024≤1) : Ends codes z :=
  finishOne r few fun a M or g w u o _ ⟨ok,s⟩ T x h _ => by
    obtain ⟨σ,rfl,_⟩ := h
    exact Gauge0.Single.checked ok s (Wild.Settle0.need a v gauge30G0All ok or g σ)
theorem one1 (v : Valid) {codes : List ℕ} {z : ℕ}
    (r : Result (decode z) (center (decode z)) codes (fair (chk1 (decode z)))) (few : z/1024≤1) : Ends codes z :=
  finishOne r few fun a M or g w u o _ ⟨ok,s⟩ T x h _ => by
    obtain ⟨σ,rfl,_⟩ := h
    exact Gauge1.Single.checked ok s (Wild.Settle1.need a v gauge30G1All ok or g σ)
theorem one2 (v : Valid) {codes : List ℕ} {z : ℕ}
    (r : Result (decode z) (center (decode z)) codes (fair (chk2 (decode z)))) (few : z/1024≤1) : Ends codes z :=
  finishOne r few fun a M or g w u o _ ⟨ok,s⟩ T x h _ => by
    obtain ⟨σ,rfl,_⟩ := h
    exact Gauge2.Single.checked ok s (Wild.Settle2.need a v gauge30G2All ok or g σ)
end Single

section Double
open T30.Twin.Search T30.Twin.Search.Surface T30.Twin.Search.Packed T30.Twin.Search.Packed.Pilot
  T30.Twin.Search.Packed.Pilot.Batch

theorem finishTwo {z : ℕ} {c : Offer → Prop}
    (r : Result (decode z) (center (decode z)) [] (fair c))
    (faces : ∀ {Y : Config} {A : Faceted Y}, Actual A → FacePrices A (decode z) (fair c).book) : Ends [] z := by
  intro Y A a e
  have p := profile a
  rw [e] at p
  exact (excluded_free r a (fun _ _ h k o u w => h o (k o u w)) (fun _ h _ => h) trivial (faces a) p.2.2.2.symm).elim

theorem two0 (v : Valid) {z : ℕ}
    (r : Result (decode z) (center (decode z)) [] (fair (chk0 (decode z)))) : Ends [] z :=
  finishTwo r fun a M or g w u o _ ⟨ok,s⟩ T x h _ => by
    obtain ⟨σ,rfl,_⟩ := h
    exact Gauge0.Double.checked ok s (Wild.Settle0.need a v gauge30G0All ok or g σ)
theorem two1 (v : Valid) {z : ℕ}
    (r : Result (decode z) (center (decode z)) [] (fair (chk1 (decode z)))) : Ends [] z :=
  finishTwo r fun a M or g w u o _ ⟨ok,s⟩ T x h _ => by
    obtain ⟨σ,rfl,_⟩ := h
    exact Gauge1.Double.checked ok s (Wild.Settle1.need a v gauge30G1All ok or g σ)
theorem two2 (v : Valid) {z : ℕ}
    (r : Result (decode z) (center (decode z)) [] (fair (chk2 (decode z)))) : Ends [] z :=
  finishTwo r fun a M or g w u o _ ⟨ok,s⟩ T x h _ => by
    obtain ⟨σ,rfl,_⟩ := h
    exact Gauge2.Double.checked ok s (Wild.Settle2.need a v gauge30G2All ok or g σ)
end Double

/-- Every class of a list of classes ends in one of the lists of triangulations `L`. -/
def All (L : List (List ℕ)) (zs : List ℕ) : Prop :=
  ∀ z∈zs, ∀ {Y : Config} (A : Faceted Y), Actual A → index A=z →
    ∃ l ∈ L, ∃ (c : ℕ) (σ : Labels.Numbering), c ∈ l ∧ Labels.Realizes A σ c

theorem none {L : List (List ℕ)} : All L [] := fun _ h => absurd h List.not_mem_nil
theorem add {L : List (List ℕ)} {codes : List ℕ} {z : ℕ} {zs : List ℕ} (e : Ends codes z)
    (inside : ∀ i∈codes, ∃ l∈L, i∈l) (r : All L zs) : All L (z::zs) := by
  intro y h Y A a i
  rcases List.mem_cons.mp h with rfl|h
  · obtain ⟨c,σ,m,q⟩ := e A a i
    obtain ⟨l,hl,t⟩ := inside c m
    exact ⟨l,hl,c,σ,t,q⟩
  · exact r y h A a i
theorem skip {L : List (List ℕ)} {z : ℕ} {zs : List ℕ} (e : Ends [] z) (r : All L zs) : All L (z::zs) :=
  add e (fun _ h => absurd h List.not_mem_nil) r
theorem app {L : List (List ℕ)} {xs ys : List ℕ} (a : All L xs) (b : All L ys) : All L (xs++ys) := by
  intro z h
  rcases List.mem_append.mp h with h|h
  · exact a z h
  · exact b z h

theorem live {L : List (List ℕ)} {zs : List ℕ} (a : All L zs)
    (cover : (census.all fun z => zs.contains z)=true) {Y : Config} (A : Faceted Y) (h : Actual A) :
    ∃ l ∈ L, ∃ (c : ℕ) (σ : Labels.Numbering), c ∈ l ∧ Labels.Realizes A σ c := by
  have m := (Census.complete h.ready h.max h.eight).1
  exact a _ (List.contains_iff_mem.mp (List.all_eq_true.mp cover _ m)) A h rfl
end
end T30.Closing
end
