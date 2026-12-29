import CriticalFK.P493EventBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Small exceptional sets from almost-sure eventual bounds. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493

theorem eventually_event_probability_lt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : ℕ → Set X)
    (hE : ∀ n, NullMeasurableSet (E n) μ)
    (ha : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n)
    {η : ℝ≥0∞} (hη : 0 < η) : ∀ᶠ n in atTop, μ (E n) < η := by
  let B := fun m => ⋃ n ≥ m, E n
  have hB (m : ℕ) : NullMeasurableSet (B m) μ :=
    NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ => hE n
  have hb : Antitone B := by
    intro m m' hmm x hx
    obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨n, hmm.trans hn, hx⟩
  have hz : μ (⋂ m, B m) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ha] with x hx
    obtain ⟨m, hm⟩ := eventually_atTop.1 hx
    intro hx
    obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp (mem_iInter.mp hx m)
    exact hm n hn hx
  have ht := tendsto_measure_iInter_atTop hB hb ⟨0, measure_ne_top _ _⟩
  rw [hz] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hη)] with n hn
  exact (measure_mono fun x hx => mem_iUnion₂.mpr ⟨n, le_rfl, hx⟩).trans_lt hn

theorem exists_event_probability_lt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : ℕ → Set X)
    (hE : ∀ n, NullMeasurableSet (E n) μ)
    (ha : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n)
    {η : ℝ≥0∞} (hη : 0 < η) : ∃ n, μ (E n) < η := by
  let B := fun m => ⋃ n ≥ m, E n
  have hB (m : ℕ) : NullMeasurableSet (B m) μ :=
    NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ => hE n
  have hb : Antitone B := by
    intro m m' hmm x hx
    obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨n, hmm.trans hn, hx⟩
  have hz : μ (⋂ m, B m) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ha] with x hx
    obtain ⟨m, hm⟩ := eventually_atTop.1 hx
    intro hx
    obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp (mem_iInter.mp hx m)
    exact hm n hn hx
  have ht := tendsto_measure_iInter_atTop hB hb ⟨0, measure_ne_top _ _⟩
  rw [hz] at ht
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hη)).exists
  exact ⟨m, (measure_mono fun x hx => mem_iUnion₂.mpr ⟨m, le_rfl, hx⟩).trans_lt hm⟩

theorem exists_positive_floor {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (hp : ∀ᵐ x ∂μ, 0 < f x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ c > 0, μ {x | f x < c} < η := by
  obtain ⟨m, hm⟩ := exists_event_probability_lt μ
    (fun n => {x | f x < 1 / ((n : ℝ) + 1)})
    (fun _ => (measurableSet_lt hf measurable_const).nullMeasurableSet)
    (by
      filter_upwards [hp] with x hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hx
      filter_upwards [eventually_ge_atTop m] with n hn
      change ¬ f x < 1 / ((n : ℝ) + 1)
      have hh : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
        gcongr
      exact not_lt_of_ge (hh.trans hm.le)) hη
  exact ⟨1 / ((m : ℝ) + 1), by positivity, hm⟩

#print axioms exists_positive_floor
end CriticalFK.P493
