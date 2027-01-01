module
public import T30.R6.Checks
public import T30.R6.GateT4
public import T30.R6.GateT5
public import T30.R6.GateT6
public import T30.R6.GateT7
public import T30.R6.GateT8

@[expose] public section
namespace T30.Wide.T
open Rims
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
theorem totals : B.plane.Totals L := by unfold Plane.Totals; decide +kernel
theorem sector : B.plane.sectors := Book.no_sectors rfl
theorem credit4 : B.plane.Words L 0 4 := by
  refine Book.words (b:=123160637923766) (by decide) (by decide) (by decide) (by decide +kernel) ?_ gate4
  intro l hl
  rw [show B.labels 0 = [0, 1, 2] by rfl] at hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl|rfl|rfl <;> apply Book.theta <;> unfold Book.angles <;> decide +kernel
theorem credit5 : B.plane.Words L 1 5 := by
  refine Book.words (b:=118752339217160) (by decide) (by decide) (by decide) (by decide +kernel) ?_ gate5
  intro l hl
  rw [show B.labels 1 = [3, 4, 5] by rfl] at hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl|rfl|rfl <;> apply Book.theta <;> unfold Book.angles <;> decide +kernel
theorem credit6 : B.plane.Words L 2 6 := by
  refine Book.words (b:=114344040510554) (by decide) (by decide) (by decide) (by decide +kernel) ?_ gate6
  intro l hl
  rw [show B.labels 2 = [6, 7, 8] by rfl] at hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl|rfl|rfl <;> apply Book.theta <;> unfold Book.angles <;> decide +kernel
theorem credit7 : B.plane.Words L 3 7 := by
  refine Book.words (b:=109935741803948) (by decide) (by decide) (by decide) (by decide +kernel) ?_ gate7
  intro l hl
  rw [show B.labels 3 = [9, 10, 11] by rfl] at hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl|rfl|rfl <;> apply Book.theta <;> unfold Book.angles <;> decide +kernel
theorem credit8 : B.plane.Words L 4 8 := by
  refine Book.words (b:=105526864324752) (by decide) (by decide) (by decide) (by decide +kernel) ?_ gate8
  intro l hl
  rw [show B.labels 4 = [12] by rfl] at hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl <;> apply Book.theta <;> unfold Book.angles <;> decide +kernel
theorem certified : Many B.plane L := ⟨totals,sector,credit4,credit5,credit6,credit7,credit8⟩
end T30.Wide.T
