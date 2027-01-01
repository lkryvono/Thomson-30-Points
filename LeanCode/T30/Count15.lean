module
public import T30.R6.Assembly

@[expose] public section
set_option maxRecDepth 8192
namespace T30.Census
open CaseGeometry Finset Assembly
noncomputable section

def one (i j : ℕ) := if i=j then 1 else 0
/-- The number of vertices with the mark `i`. -/
def mult (c : Label → ℕ) (i : ℕ) := ∑ j, one i (c j)

def possible (a b c : ℕ) :=
  Nat.ble (2*a) (12+b+2*c) && Nat.ble (2*b+3*c) (18+a)
def code (a b c : ℕ) := a + 32*b + 1024*c
def listAt (c : ℕ) := (List.range 32).flatMap fun b =>
  ((List.range 32).filter fun a => possible a b c).map fun a => code a b c
def census := listAt 0 ++ (listAt 1 ++ listAt 2)

theorem mem {a b c : ℕ} (p : a<32) (q : b<32) (r : c≤2) (g : possible a b c = true) :
    code a b c ∈ census := by
  have t : code a b c ∈ listAt c :=
    List.mem_flatMap.mpr ⟨b,List.mem_range.mpr q,List.mem_map.mpr
      ⟨a,List.mem_filter.mpr ⟨List.mem_range.mpr p,g⟩,rfl⟩⟩
  rw [census,List.mem_append,List.mem_append]
  obtain h|h|h : c=0 ∨ c=1 ∨ c=2 := by omega
  · exact Or.inl (h ▸ t)
  · exact Or.inr (Or.inl (h ▸ t))
  · exact Or.inr (Or.inr (h ▸ t))

variable {Y : Config} (A : Faceted Y)
def color (i : Label) := deg A i - 4
def n (q : ℕ) := mult (color A) q
def index := code (n A 0) (n A 3) (n A 4)

variable {A}
theorem eight_mark (u : Label → ℕ) : mult (fun i => u i-4) 4 = (univ.filter (fun i => u i=8)).card := by
  have e (i : Label) : one 4 (u i-4) = if u i = 8 then 1 else 0 := by
    unfold one; split_ifs <;> omega
  unfold mult
  simp_rw [e]
  simp
theorem eight_count (A : Faceted Y) : n A 4 = (eight A).card := eight_mark (deg A)

theorem counts (g : Ready30 A) (hi : ∀ i, deg A i ≤ 8) :
    n A 0+n A 1+n A 2+n A 3+n A 4=30 ∧
    4*n A 0+5*n A 1+6*n A 2+7*n A 3+8*n A 4=168 := by
  have facts (i : Label) :
      one 0 (color A i)+one 1 (color A i)+one 2 (color A i)+one 3 (color A i)+one 4 (color A i)=1 ∧
      4*one 0 (color A i)+5*one 1 (color A i)+6*one 2 (color A i)+7*one 3 (color A i)+8*one 4 (color A i)=deg A i := by
    have low : 4 ≤ deg A i := g.four i
    have h := hi i
    unfold one color
    have : deg A i=4 ∨ deg A i=5 ∨ deg A i=6 ∨ deg A i=7 ∨ deg A i=8 := by omega
    rcases this with e|e|e|e|e <;> rw [e] <;> decide +kernel
  have u := sum_congr (s₁:=univ) rfl (fun i _ => (facts i).1)
  have v := sum_congr (s₁:=univ) rfl (fun i _ => (facts i).2)
  have total : (∑ i, deg A i) = 168 := g.degrees
  simp only [n,mult,mul_sum]
  simp only [sum_add_distrib] at u v
  exact ⟨by simpa [Label] using u,v.trans total⟩

theorem complete (g : Ready30 A) (hi : ∀ i, deg A i ≤ 8) (lo : (eight A).card ≤ 2) :
    index A ∈ census ∧ n A 1 + 2*n A 0 = 12+n A 3+2*n A 4 ∧
      n A 2 + 2*n A 3 + 3*n A 4 = 18+n A 0 := by
  rw [← eight_count] at lo
  obtain ⟨a,b⟩ := counts g hi
  refine ⟨mem (by omega) (by omega) lo ?_,by omega,by omega⟩
  simp only [possible,Bool.and_eq_true,Nat.ble_eq]
  omega
end
end T30.Census
