import CriticalFK.F04LocalChangeOfLaw
import CriticalFK.F04StoppedPathInformation

/-! # Consistency of the actual compactly stopped change-of-law measures. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

theorem localLaw_apply {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b) (T : ℝ≥0)
    {A : Set CadlagPath} (hA : MeasurableSet A) :
    localLaw P z a b T A = ENNReal.ofReal ((killedPower 2 z)⁻¹ *
      ∫ w in A, killedPower 2 (z + w.val (boxExit z a b T w)) ∂P) := by
  have hi : Integrable (localWeight z a b T) (P.restrict A) :=
    (integrable_stopped_power hP ha hz T 2).integrableOn.const_mul _
  rw [localLaw, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (localWeight_nonneg z a b T))]
  congr 1
  exact integral_const_mul _ _

theorem localLaw_agree_at_smaller_exit {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {a b a' b' : ℝ} (ha : 0 < a) (ha' : 0 < a') {z : ℝ × ℝ}
    (hz : z ∈ Icc a b ×ˢ Icc a b) (hz' : z ∈ Icc a' b' ×ˢ Icc a' b')
    (T T' : ℝ≥0) (hle : ∀ w, boxExit z a b T w ≤ boxExit z a' b' T' w)
    {A : Set CadlagPath} (hA : MeasurableSet[(boxExit_stopping h𝓕 z a b T).measurableSpace] A) :
    localLaw P z a b T A = localLaw P z a' b' T' A := by
  have hAm : MeasurableSet A := (boxExit_stopping h𝓕 z a b T).measurableSpace_le _ hA
  rw [localLaw_apply hP ha hz T hAm, localLaw_apply hP ha' hz' T' hAm,
    boxExit_harmonic_sampling hP h𝓕 ha' hz' T' (measurable_boxExit h𝓕 z a b T)
      (boxExit_stopping h𝓕 z a b T) hle hA]

theorem localLaw_map_smaller_exit {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {a b a' b' : ℝ} (ha : 0 < a) (ha' : 0 < a') {z : ℝ × ℝ}
    (hz : z ∈ Icc a b ×ˢ Icc a b) (hz' : z ∈ Icc a' b' ×ˢ Icc a' b')
    (T T' : ℝ≥0) (hle : ∀ w, boxExit z a b T w ≤ boxExit z a' b' T' w) :
    (localLaw P z a' b' T').map (stoppedSample (boxExit z a b T)) =
      (localLaw P z a b T).map (stoppedSample (boxExit z a b T)) := by
  have h𝓕 := Markov.raw_increment_filtration hP
  have hm := measurable_stoppedSample (measurable_boxExit h𝓕 z a b T)
  ext B hB
  rw [Measure.map_apply hm hB, Measure.map_apply hm hB]
  exact (localLaw_agree_at_smaller_exit hP h𝓕 ha ha' hz hz' T T' hle
    ((measurable_stoppedSample_stopping h𝓕 (boxExit_stopping h𝓕 z a b T)) hB)).symm

def stoppedLocalLaw (P : Measure CadlagPath) (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0) :
    Measure StoppedPath := (localLaw P z a b T).map (stoppedSample (boxExit z a b T))

theorem stoppedLocalLaw_probability {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b) (T : ℝ≥0) :
    IsProbabilityMeasure (stoppedLocalLaw P z a b T) := by
  letI := localLaw_probability hP ha hz T
  exact (Measure.isProbabilityMeasure_map_iff (measurable_stoppedSample
    (measurable_boxExit (Markov.raw_increment_filtration hP) z a b T)).aemeasurable).mpr inferInstance

theorem stoppedLocalLaw_consistency {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {a b a' b' : ℝ} (ha : 0 < a) (ha' : 0 < a') {z : ℝ × ℝ}
    (hz : z ∈ Icc a b ×ˢ Icc a b) (hz' : z ∈ Icc a' b' ×ˢ Icc a' b')
    (T T' : ℝ≥0) (hle : ∀ w, boxExit z a b T w ≤ boxExit z a' b' T' w) :
    (stoppedLocalLaw P z a' b' T').map (restrictStopped z a b T) = stoppedLocalLaw P z a b T := by
  have h𝓕 := Markov.raw_increment_filtration hP
  rw [stoppedLocalLaw, Measure.map_map (measurable_restrictStopped hP z a b T)
    (measurable_stoppedSample (measurable_boxExit h𝓕 z a' b' T'))]
  have he : restrictStopped z a b T ∘ stoppedSample (boxExit z a' b' T') =
      stoppedSample (boxExit z a b T) := funext fun w => restrictStopped_sample z a b T hle w
  rw [he]
  exact localLaw_map_smaller_exit hP ha ha' hz hz' T T' hle

#print axioms localLaw_agree_at_smaller_exit
#print axioms stoppedLocalLaw_consistency

end CriticalFK.F04.Localization
