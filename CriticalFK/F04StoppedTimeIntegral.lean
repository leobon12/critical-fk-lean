import CriticalFK.F04HarmonicSampling
import CriticalFK.F04StoppedPathInformation

/-! # Conditional harmonic weights before a compact exit and time truncation. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Localization

theorem boxExit_harmonic_survival_integral {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b)
    (T s : ℝ≥0) :
    (∫ w in {w | s < boxExit z a b T w}, killedPower 2 (z + w.val (boxExit z a b T w)) ∂P) =
      ∫ w in {w | s < boxExit z a b T w}, killedPower 2 (z + w.val s) ∂P := by
  have h𝓕 := Markov.raw_increment_filtration hP
  have hτ := boxExit_stopping h𝓕 z a b T
  have hm := measurable_boxExit h𝓕 z a b T
  have hσ : IsStoppingTime _ (fun w => ((min (boxExit z a b T w) s : ℝ≥0) : WithTop ℝ≥0)) :=
    hτ.min_const s
  have hA : MeasurableSet[hσ.measurableSpace] {w | s < boxExit z a b T w} := by
    apply (hτ.measurableSet_min_const_iff _).mpr
    constructor
    · simpa only [WithTop.coe_lt_coe] using hτ.measurableSet_gt' s
    · simpa only [WithTop.coe_lt_coe] using hτ.measurableSet_gt s
  have h := boxExit_harmonic_sampling hP h𝓕 ha hz T (hm.min measurable_const) hσ
    (fun w => min_le_left _ _) hA
  rw [← h]
  apply setIntegral_congr_fun (hσ.measurableSpace_le _ hA)
  intro w hw
  dsimp only
  rw [min_eq_right hw.le]

lemma integral_before_time {τ T : ℝ≥0} (hτT : τ ≤ T) (f : ℝ → ℝ) :
    (∫ r in (0 : ℝ)..(T : ℝ), if r.toNNReal < τ then f r else 0) =
      ∫ r in (0 : ℝ)..(τ : ℝ), f r := by
  let A : Set ℝ := {r | r.toNNReal < τ}
  have hA : MeasurableSet A := measurableSet_lt measurable_real_toNNReal measurable_const
  have hset : A ∩ Ioc (0 : ℝ) (T : ℝ) = Ioo 0 (τ : ℝ) := by
    ext r
    constructor
    · rintro ⟨hr, h0, hT⟩
      have hc : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r h0.le
      refine ⟨h0, ?_⟩
      change r.toNNReal < τ at hr
      rw [← hc]
      exact_mod_cast hr
    · rintro ⟨h0, hτ⟩
      refine ⟨?_, h0, hτ.le.trans (by exact_mod_cast hτT)⟩
      change r.toNNReal < τ
      exact_mod_cast (show (r.toNNReal : ℝ) < (τ : ℝ) by rw [Real.coe_toNNReal r h0.le]; exact hτ)
  change (∫ r in (0 : ℝ)..(T : ℝ), A.indicator f r) = _
  rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_indicator hA,
    Measure.restrict_restrict hA, hset, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le τ.coe_nonneg]

#print axioms boxExit_harmonic_survival_integral
#print axioms integral_before_time

end CriticalFK.F04.Localization
