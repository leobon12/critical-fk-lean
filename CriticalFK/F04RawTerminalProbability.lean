import CriticalFK.F04RawExhaustion
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Positive compact exits at bounded times have vanishing raw probability. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

def positiveExitEvent (z : ℝ × ℝ) (n : ℕ) (M : ℝ≥0) : Set CadlagPath :=
  {w | exitLevel z n w ≤ M ∧ z + w.val (exitLevel z n w) ∈ positiveQuadrant}

lemma measurable_positiveExitEvent {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    (z : ℝ × ℝ) (n : ℕ) (M : ℝ≥0) : MeasurableSet (positiveExitEvent z n M) := by
  have hm : Measurable (exitLevel z n) := measurable_boxExit (Markov.raw_increment_filtration hP) z _ _ _
  have hv : Measurable (fun w : CadlagPath => z + w.val (exitLevel z n w)) :=
    measurable_const.add (measurable_cadlag_evaluation.comp (measurable_id.prodMk hm))
  exact (measurableSet_le hm measurable_const).inter
    (hv (isOpen_Ioi.prod isOpen_Ioi).measurableSet)

theorem raw_positiveExit_probability_tendsto {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) (M : ℝ≥0) :
    Tendsto (fun n => P (positiveExitEvent z n M)) atTop (𝓝 0) := by
  letI := hP.1
  have he : ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop, w ∈ positiveExitEvent z n M ↔ w ∈ (∅ : Set CadlagPath) := by
    filter_upwards [raw_eventually_terminal_killed hP hz M] with w hw
    filter_upwards [hw] with n hn
    simp only [positiveExitEvent, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    exact hn
  simpa only [measure_empty] using
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (measurable_positiveExitEvent hP z · M) he

lemma positiveExitEvent_at_stop {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    (z : ℝ × ℝ) (n : ℕ) (M : ℝ≥0) :
    MeasurableSet[(boxExit_stopping (Markov.raw_increment_filtration hP) z
      (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ((n : ℝ≥0) + 1)).measurableSpace]
      (positiveExitEvent z n M) := by
  have h𝓕 := Markov.raw_increment_filtration hP
  have hσ := boxExit_stopping h𝓕 z (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ((n : ℝ≥0) + 1)
  have hm := measurable_finite_stop hσ
  have hv : Measurable[hσ.measurableSpace] (fun w : CadlagPath => z + w.val (exitLevel z n w)) := by
    have h := measurable_stoppedValue (raw_progressive_rightCont h𝓕) hσ
    have h' : Measurable[hσ.measurableSpace] (fun w => z +
        stoppedValue (fun t (w : CadlagPath) => w.val t)
          (fun w => (exitLevel z n w : WithTop ℝ≥0)) w) := measurable_const.add h
    simpa only [stoppedValue, WithTop.untopA, WithTop.untopD_coe] using h'
  exact (measurableSet_le hm measurable_const).inter
    (hv (isOpen_Ioi.prod isOpen_Ioi).measurableSet)

#print axioms raw_positiveExit_probability_tendsto

end CriticalFK.F04.Localization
