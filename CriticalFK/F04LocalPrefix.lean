import CriticalFK.F04StoppedDensityBound
import CriticalFK.F04ProjectiveLocalLaw

/-! # Exact surviving-prefix law at a compact localization. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Localization

def prefixRead (z : ℝ × ℝ) (t : ℝ≥0) (w : CadlagPath) : CoordinatePath :=
  stoppedPrefix t (translatedPath z w)

lemma measurable_prefixRead (z : ℝ × ℝ) (t : ℝ≥0) : Measurable (prefixRead z t) :=
  (measurable_stoppedPrefix t).comp (measurable_translatedPath z)

lemma prefixRead_stopPath (z : ℝ × ℝ) (t : ℝ≥0) (w : CadlagPath) :
    prefixRead z t (stopPath t w) = prefixRead z t w := by
  funext s
  simp only [prefixRead, stoppedPrefix, translatedPath, stopPath_apply, min_assoc, min_self]

def finiteSurvivingDensity (z : ℝ × ℝ) (n : ℕ) (t : ℝ≥0) (w : CadlagPath) : ℝ≥0∞ :=
  if t < exitLevel z n w then
    ENNReal.ofReal ((killedPower 2 z)⁻¹ * killedPower 2 (z + w.val t)) else 0

lemma measurable_finiteSurvivingDensity {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    (z : ℝ × ℝ) (n : ℕ) (t : ℝ≥0) : Measurable (finiteSurvivingDensity z n t) := by
  apply Measurable.ite (measurableSet_lt measurable_const
    (measurable_boxExit (Markov.raw_increment_filtration hP) z _ _ _)) _ measurable_const
  exact (measurable_const.mul ((measurable_killedPower 2).comp
    (measurable_const.add ((measurable_pi_apply t).comp measurable_subtype_coe)))).ennreal_ofReal

theorem localLaw_prefix_event {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {n : ℕ} (hz : z ∈ coreBox n) (t : ℝ≥0)
    {B : Set CoordinatePath} (hB : MeasurableSet B) :
    localLaw P z (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ((n : ℝ≥0) + 1)
      ({w | t < exitLevel z n w} ∩ prefixRead z t ⁻¹' B) =
      (P.withDensity (finiteSurvivingDensity z n t)) (prefixRead z t ⁻¹' B) := by
  let τ := exitLevel z n
  let E := {w | t < τ w}
  let A := E ∩ prefixRead z t ⁻¹' B
  have h𝓕 := Markov.raw_increment_filtration hP
  have hτ := boxExit_stopping h𝓕 z (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ((n : ℝ≥0) + 1)
  have hmτ : Measurable τ := measurable_boxExit h𝓕 z _ _ _
  have hσ : IsStoppingTime _ (fun w => ((min (τ w) t : ℝ≥0) : WithTop ℝ≥0)) := hτ.min_const t
  have hE : MeasurableSet[hσ.measurableSpace] E := by
    apply (hτ.measurableSet_min_const_iff _).mpr
    constructor
    · simpa only [E, τ, exitLevel, WithTop.coe_lt_coe] using hτ.measurableSet_gt' t
    · simpa only [E, τ, exitLevel, WithTop.coe_lt_coe] using hτ.measurableSet_gt t
  have hA : MeasurableSet[hσ.measurableSpace] A := by
    have hm := (measurable_prefixRead z t).comp (measurable_stoppedSample_stopping h𝓕 hσ).snd
    have he : A = E ∩ (fun w => prefixRead z t (stopPath (min (τ w) t) w)) ⁻¹' B := by
      ext w
      by_cases hw : w ∈ E
      · simp only [A, mem_inter_iff, mem_preimage, hw, true_and]
        rw [min_eq_right (show t ≤ τ w from hw.le), prefixRead_stopPath]
      · simp only [A, mem_inter_iff, hw, false_and]
    rw [he]
    exact hE.inter (hm hB)
  have hAm := hσ.measurableSpace_le _ hA
  have hEm := hσ.measurableSpace_le _ hE
  change localLaw P z _ _ _ A = _
  rw [localLaw_at_stop hP h𝓕 (by positivity) hz _ (hmτ.min measurable_const) hσ
    (fun _ => min_le_left _ _) hA]
  have he : (∫⁻ w in A, ENNReal.ofReal (killedPower 2 (z + w.val (min (τ w) t))) ∂P) =
      ∫⁻ w in A, ENNReal.ofReal (killedPower 2 (z + w.val t)) ∂P := by
    apply setLIntegral_congr_fun hAm
    intro w hw
    have ht : t < τ w := hw.1
    dsimp only
    rw [min_eq_right ht.le]
  rw [he, withDensity_apply _ ((measurable_prefixRead z t) hB)]
  have hd : finiteSurvivingDensity z n t = E.indicator
      (fun w => ENNReal.ofReal ((killedPower 2 z)⁻¹) * ENNReal.ofReal (killedPower 2 (z + w.val t))) := by
    funext w
    by_cases hw : t < τ w
    · simp only [finiteSurvivingDensity, τ, if_pos hw, E, mem_setOf_eq, hw,
        indicator_of_mem, ENNReal.ofReal_mul (inv_nonneg.mpr (killedPower_nonneg 2 z)), ite_true]
    · simp only [finiteSurvivingDensity, τ, if_neg hw, E, mem_setOf_eq, hw,
        indicator_of_notMem, not_false_eq_true, ite_false]
  rw [hd, setLIntegral_indicator hEm]
  exact (lintegral_const_mul _ ((measurable_killedPower 2).comp
    (measurable_const.add ((measurable_pi_apply t).comp measurable_subtype_coe))).ennreal_ofReal).symm

#print axioms localLaw_prefix_event

end CriticalFK.F04.Localization
