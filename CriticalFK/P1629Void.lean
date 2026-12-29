import CriticalFK.P867Plan

/-! P1629: `P867.Gap4` (one neutral mark used at two places) holds for random size and for exactly n edges, since the
clause `MarksSeparate` stands in `marksHaveShape`: no such chart is realized. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1629
open I01

theorem separate_of {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (h : c.Realized x P m) :
    P867.Separate c m := by
  have h1 : MarksSeparate (mosaicRequests c.key.requests) m := h.1.1.2.2
  intro i j a b ha hb lo hi lo' hi' k h2 h3
  have := h1 i j a b ha hb lo hi lo' hi' k (by cases a <;> exact h2) (by cases b <;> exact h3)
  refine ⟨this.1, this.2.1, ?_⟩
  have e : ∀ r q, P867.markAxis r q = I01.markAxis r q := fun r q => by cases q <;> rfl
  rw [e, e]; exact this.2.2

theorem gap4_void : CriticalFK.P867.Gap4 := by
  intro Ω _ p _ _ c _ bound h
  refine absurd ?_ h
  rw [show {z | z ∈ stableChartEvent p c bound ∧ ¬ P867.Separate c z.2} = ∅ from ?_, measure_empty]
  refine eq_empty_iff_forall_notMem.mpr fun z hz => hz.2 ?_
  obtain ⟨j, hj⟩ := hz.1.exists
  exact separate_of hj.2

#print axioms gap4_void
end CriticalFK.P1629
