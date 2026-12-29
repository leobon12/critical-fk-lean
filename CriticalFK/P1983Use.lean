import CriticalFK.P1983Main
import CriticalFK.P1893Plan

/-! P1983: the clause `Unit` at equal marks (for `P1893.Gap4`), and the proof of `P1893.Gap3`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1983
open I01 P865
open P1751 (requests)
open P1752 (isCut)
open P1598 (rq pc)
open P1893 (Draft Parallel)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample}

theorem before_end {R : ℕ} {t u : ℝ} (h : ⌊(R : ℝ) * t⌋₊ < ⌊(R : ℝ) * u⌋₊) (hu : u ≤ 1) : t ≤ 1 := by
  by_contra ht
  exact absurd (Nat.floor_mono (mul_le_mul_of_nonneg_left (hu.trans (not_le.1 ht).le) (Nat.cast_nonneg R))) (not_le.2 h)

/-- A good chart has the clause at its own marks. -/
theorem unit_self (D : Draft c P m x) : Unit c m m := by
  intro r hr hc t ht
  refine ⟨?_, id⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  have hi : (rq c)[i]? = some r := hi
  have hv := (adm D).valid i r hi
  cases r with
  | central u v =>
    have h1 := hv.2.2.2.2.2.2.2.2.1
    have h2 := hv.2.2.2.2.2.2.2.2.2.1
    simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact before_end (R := palmBlue x) h2 h1
    · exact h1
  | chunk a ε u v =>
    obtain ⟨-, e1, z1, s1, runs1, -, he1, -, -, -, hs1, o1, -⟩ := ring_read (r := .chunk a ε u v) rfl hv
    obtain ⟨e2, g1, -, -, -, -, -, g5⟩ := jump_of hi rfl (jump_x D hi rfl)
    cases he1.symm.trans g1
    rcases g5 with ⟨-, h⟩ | ⟨s', runs', hs', -, -, h7⟩
    · cases h
    obtain ⟨q1, q2, -⟩ := h7 a ε u v rfl
    unfold MosaicPiece.Valid at hv
    rw [request_eq] at hv
    have h1 := hv.2.2.2.2.2.2.2.2.2.1
    have h2 : (pc c x P m i (.chunk a ε u v)).outerStart < (pc c x P m i (.chunk a ε u v)).outerStop := o1
    rw [q1, q2] at h2
    simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact before_end h2 h1
    · exact h1
  | _ => cases hc

/-- `P1893.Gap3`: a map which shows the requests in the order of a good chart is a good chart. -/
theorem Gap3_of : P1893.Gap3 :=
  fun c hc P P' hP hP' m x m' y D H => Order'_of c hc P P' hP hP' m x m' y D H H.unit

end CriticalFK.P1983
