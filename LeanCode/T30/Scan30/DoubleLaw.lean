module
meta import T30Reader
public import T30.Scan30.DoublePrefix
public import T30.Scan30.DoubleCore
public import T30.QPublic

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open T30.Search T30.Twin.Search T30.Twin.Search.Packed T30.Twin.Search.Packed.Wild
namespace T30.Twin.Search.Packed.Pilot.Batch
@[expose] public section
set_option autoImplicit false
noncomputable section
open T30.Exit6
abbrev Shelf := Request → Prop

def Found (Ω : Family) (codes : List Nat) :=
  ∃ (T : Target) (v : View) (h : Hit) (w : Nat → Nat → Bool), Ω T v ∧
    h.code ∈ codes ∧ T30.Exit6.shape h.code=true ∧ light w h=true ∧
    ∀ x y, x<nPoints → y<nPoints → w x y=true → T.adj x y

structure Context (t : Tables30) (Ω : Family) (codes : List Nat) : Prop where
  atlas : Atlas t Ω
  turn : Turning t Ω
  roster : Roster codes
  away : ¬Found Ω codes

def budget (f : Shelf) (t : Tables30) (Ω : Family) :=
  f (Pilot.P13 t Ω) ∧ f (Pilot.P16 t Ω)

def terms (o : Offer) : T30.Exit6.Job :=
  ⟨o.cuts,o.code,(o.exits.filter (fun x => x.2==0)).map Prod.fst⟩
def seams (o : Offer) :=
  (o.exits.filter (fun x => !(x.2==0))).map Prod.snd
variable {t : Tables30} {Ω : Family} {codes : List Nat} {o : Offer}

theorem shut (ctx : Context t Ω codes) (proof : Proved t o)
    (star : Pilot.P13 t Ω o) (face : Pilot.P16 t Ω o)
    (ends : (terms o).Bound codes) (kids : ∀ x∈seams o, Refuted t Ω x) :
    Refuted t Ω o.root := by
  refine checked proof ctx.atlas ctx.turn star face ?_
  intro e he
  unfold discharge
  split
  next zero =>
    intro T v h q
    have mem : e.1 ∈ (terms o).exits :=
      List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,by simp [zero]⟩,rfl⟩
    obtain ⟨w,inC,sh,lt⟩ := T30.Exit6.Job.exact ends ctx.roster mem
    exact ctx.away ⟨T,v,w,_,h,inC,sh,lt,fun x y hx hy z => q x y (by omega) (by omega) z⟩
  next nz =>
    exact kids e.2 (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,by simp [nz]⟩,rfl⟩)

def legal (t : Tables30) (Ω : Family) (n : Nat) (w : List Nat) (T : Target) (v : View) :=
  w.length=n ∧ (∀ g∈w, g∈[4,5,6,7,8]) ∧ Wheel.fits t n w=true ∧ Wheel.unique w=true ∧
  Ω T v ∧ Proper T t v ∧ Encoded t (rawRow (Wheel.header n w)) v ∧
  CapInside (rawRow (Wheel.header n w)) v ∧ T.deg 0=n ∧
  ∃ u, Star.Cyclic T 0 u ∧ Wheel.key w=Star.numeral (fun j => T.deg (u j)-3) n

structure Bills where
  book : Shelf
  fees : P.Entry → Prop

def Result (t : Tables30) (n : Nat) (codes : List Nat) (b : Bills) :=
  ∀ {Ω : Family}, Atlas t Ω → Turning t Ω →
    b.book (Pilot.P13 t Ω) → b.book (Pilot.P16 t Ω) →
    ∀ {p : P.Entry}, b.fees p → ∀ w T v, legal t Ω n w T v →
    P.PriceOK (Star.allows t T) p → Found Ω codes

-- Split the Prefix enumerator into independent short lists.
abbrev Span := Nat × Nat × Nat × Nat × Nat × Nat × List Nat × Nat
def spanOf (first : Nat) (u : Tables30) (q : List Nat) (r : Nat) : Span :=
  (first,u.d4,u.d5,u.d6,u.d7,u.d8,q,r)
def readSpan (n : Nat) : Span → List Ticket
  | (x,a,b,c,d,e,q,r) => Prefix.loop n x ⟨a,b,c,d,e⟩ q r
def divide : Nat → Nat → Tables30 → List Nat → Nat → List Span
  | 0,x,u,q,r => [spanOf x u q r]
  | _+1,x,u,q,0 => [spanOf x u q 0]
  | m+1,x,u,q,r+1 => Prefix.allowed.flatMap fun i =>
    if x≤i ∧ 0<classCount u i then
      divide m (if x=0 then i else x) (Prefix.push u i) (i::q) r else []

theorem recoverSpan (n m x : Nat) (u : Tables30) (q : List Nat) (r : Nat) :
    (divide m x u q r).flatMap (readSpan n)=Prefix.loop n x u q r := by
  induction m generalizing x u q r with
  | zero => simp [divide,readSpan,spanOf]
  | succ m ih =>
    cases r with
    | zero => simp [divide,readSpan,spanOf]
    | succ r =>
      rw [divide,List.flatMap_assoc,Prefix.loop]
      refine congrArg (fun f => List.flatMap f Prefix.allowed) ?_
      funext i
      split
      · apply ih
      · rfl

def spans (t : Tables30) (n : Nat) := divide 5 0 (Prefix.push t n) [] n
def Page (t : Tables30) (n : Nat) (codes : List Nat) (b : Bills) (s : List Span) :=
  ∀ {Ω : Family}, Context t Ω codes → b.book (Pilot.P13 t Ω) → b.book (Pilot.P16 t Ω) →
  ∀ {p : P.Entry}, b.fees p → All t Ω n p (s.flatMap (readSpan n))

def join (a b : Bills) : Bills :=
  ⟨fun f => a.book f ∧ b.book f,fun p => a.fees p ∧ b.fees p⟩

theorem pair {a b : Bills} {l r : List Span} {n : Nat}
    (h : Page t n codes a l) (g : Page t n codes b r) :
    Page t n codes (join a b) (l++r) := by
  intro Ω ctx p q e k x mem
  rw [List.flatMap_append,List.mem_append] at mem
  exact mem.elim (h ctx p.1 q.1 k.1 x) (g ctx p.2 q.2 k.2 x)

theorem finish {b : Bills} {n : Nat} {s : List Span}
    (ok : Page t n codes b s) (full : spans t n=s) (roster : Roster codes) :
    Result t n codes b := by
  intro Ω atlas turns stars faces p paid w T v root valid
  apply Classical.byContradiction
  intro no
  obtain ⟨len,bd,fit,small,h,hv,e,c,d,u,cyc,key⟩ := root
  have ctx : Context t Ω codes := ⟨atlas,turns,roster,no⟩
  have all := ok ctx stars faces paid
  rw [←full,spans,recoverSpan] at all
  rcases all _ (Prefix.covered t n w len bd fit small) with f|denied
  · obtain ⟨l,a,b,y,ll,la,lb,over,row⟩ := f
    let k := Star.keyCode t l 0 n a b (Wheel.key w)
    have yes : Star.allows t T l 0 k := by
      refine ⟨u,fun j => T.deg (u j)-3,a,b,cyc,la,lb,fun _ _ => .inl rfl,?_⟩
      unfold k
      rw [key,d]
    have limit := valid l ll [0] (by simp) (by simp)
      (fun _ => k) (fun _ => y) (by
        intro j hj
        have eq := List.mem_singleton.mp hj
        subst j
        exact ⟨yes,row⟩)
    simp at limit
    omega
  · exact denied ⟨T,v,h,hv,e,c⟩
end
end

end T30.Twin.Search.Packed.Pilot.Batch
