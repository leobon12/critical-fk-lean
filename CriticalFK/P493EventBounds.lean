import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! Turning a uniform almost-sure eventual assertion into measurable bad events. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493

/-- The parameter strengthens the filling test. A single deterministic test
then gives small measurable exceptional sets at every sufficiently late index. -/
theorem uniform_event_hulls {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : ℕ → ℕ → Set X)
    (hE : ∀ m n, NullMeasurableSet (E m n) μ)
    (hm : ∀ m m' n, m ≤ m' → E m' n ⊆ E m n)
    (ha : ∀ᵐ x ∂μ, ∃ m, ∀ n, m ≤ n → x ∉ E m n)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ m, ∀ n, m ≤ n → ∃ U : Set X,
      MeasurableSet U ∧ E m n ⊆ U ∧ μ U < ε := by
  let B := fun m => ⋃ n ≥ m, E m n
  have hB (m : ℕ) : NullMeasurableSet (B m) μ :=
    NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ => hE m n
  have hb : Antitone B := by
    intro m m' hmm x hx
    obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨n, hmm.trans hn, hm m m' n hmm hx⟩
  have hz : μ (⋂ m, B m) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ha] with x hx
    obtain ⟨m, hm⟩ := hx
    intro hx
    obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp (mem_iInter.mp hx m)
    exact hm n hn hx
  have ht := tendsto_measure_iInter_atTop hB hb ⟨0, measure_ne_top _ _⟩
  rw [hz] at ht
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨m, fun n hn => ⟨toMeasurable μ (E m n),
    measurableSet_toMeasurable _ _, subset_toMeasurable _ _, ?_⟩⟩
  rw [measure_toMeasurable]
  exact (measure_mono fun x hx => mem_iUnion₂.mpr ⟨n, hn, hx⟩).trans_lt hm

#print axioms uniform_event_hulls
end CriticalFK.P493
