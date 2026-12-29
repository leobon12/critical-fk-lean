import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

/-- Compact null sets suffice to test absolute continuity of a finite
Borel measure on the line. -/
theorem measure_ac_of_compact_null (ν : Measure ℝ) [IsFiniteMeasure ν]
    (h : ∀ K : Set ℝ, IsCompact K → volume K = 0 → ν K = 0) : ν ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hnull
  rw [hs.measure_eq_iSup_isCompact ν]
  simp only [ENNReal.iSup_eq_zero]
  intro K hKs hK
  exact h K hK (measure_mono_null hKs hnull)

/-- Increments dominated by an absolutely continuous finite measure imply
absolute continuity of a metric-valued curve. -/
theorem absolutelyContinuous_of_increment_measure {X : Type*} [PseudoMetricSpace X]
    (f : ℝ → X) (a b : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ν ≪ volume)
    (hinc : ∀ c ∈ uIcc a b, ∀ d ∈ uIcc a b,
      dist (f c) (f d) ≤ (ν (uIoc c d)).toReal) :
    AbsolutelyContinuousOnInterval f a b := by
  let s := fun E : ℕ × (ℕ → ℝ × ℝ) =>
    ⋃ i ∈ Finset.range E.1, uIoc (E.2 i).1 (E.2 i).2
  have hs (E : ℕ × (ℕ → ℝ × ℝ)) : MeasurableSet (s E) := by
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun _ _ => measurableSet_uIoc)
  have ht : Tendsto (fun E => ∫⁻ x in s E, ν.rnDeriv volume x)
      AbsolutelyContinuousOnInterval.totalLengthFilter (𝓝 0) :=
    tendsto_setLIntegral_zero (ν.lintegral_rnDeriv_lt_top volume).ne
      AbsolutelyContinuousOnInterval.tendsto_volume_totalLengthFilter_nhds_zero
  have heq (E : ℕ × (ℕ → ℝ × ℝ)) :
      (∫⁻ x in s E, ν.rnDeriv volume x) = ν (s E) := by
    rw [← withDensity_apply _ (hs E), Measure.withDensity_rnDeriv_eq ν volume hν]
  simp_rw [heq] at ht
  have ht' := ENNReal.toReal_zero ▸
    (ENNReal.continuousAt_toReal (by simp)).tendsto.comp ht
  apply squeeze_zero' _ _ (ht'.mono_left inf_le_left)
  · exact Eventually.of_forall (fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg))
  have hev : ∀ᶠ E in AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
      𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b),
      E ∈ AbsolutelyContinuousOnInterval.disjWithin a b :=
    eventually_inf_principal.mpr (by simp)
  filter_upwards [hev] with E hE
  change _ ≤ ν.real (s E)
  rw [measureReal_biUnion_finset hE.2 (fun _ _ => measurableSet_uIoc)]
  exact Finset.sum_le_sum (fun i hi => hinc _ (hE.1 i hi).1 _ (hE.1 i hi).2)

end CriticalFK.P29
