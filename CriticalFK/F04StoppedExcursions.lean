import CriticalFK.F04ExcursionMeasurability

/-! # Excursion bounds as statements about the finite stopped-path laws. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

def stoppedExcursionEvent (z : ℝ × ℝ) (n : ℕ) (M : ℝ≥0) (ε : ℝ) : Set StoppedPath :=
  {v | (levelRestriction z n v).1 ≤ M ∧
    z + (levelRestriction z n v).2.val (levelRestriction z n v).1 ∈ positiveQuadrant ∧
    Excursion z ε (levelRestriction z n v).1 v.1 v.2}

lemma measurable_stoppedExcursionEvent {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    (z : ℝ × ℝ) (n : ℕ) (M : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasurableSet (stoppedExcursionEvent z n M ε) := by
  have hm : Measurable (levelRestriction z n) := measurable_restrictStopped hP z _ _ _
  have hv : Measurable (fun v : StoppedPath =>
      z + (levelRestriction z n v).2.val (levelRestriction z n v).1) :=
    measurable_const.add (measurable_cadlag_evaluation.comp (hm.snd.prodMk hm.fst))
  exact (measurableSet_le hm.fst measurable_const).inter
    ((hv (isOpen_Ioi.prod isOpen_Ioi).measurableSet).inter
      (measurableSet_excursion z hε hm.fst measurable_fst measurable_snd))

lemma stoppedExcursionEvent_preimage (z : ℝ × ℝ) {m n : ℕ} (hmn : m ≤ n)
    (M : ℝ≥0) (ε : ℝ) :
    stoppedSample (exitLevel z n) ⁻¹' stoppedExcursionEvent z m M ε =
      positiveExitEvent z m M ∩ {w | Excursion z ε (exitLevel z m w) (exitLevel z n w) w} := by
  ext w
  have he : levelRestriction z m (stoppedSample (exitLevel z n) w) =
      stoppedSample (exitLevel z m) w := restrictStopped_sample z _ _ _ (exitLevel_mono z hmn) w
  simp only [mem_preimage, stoppedExcursionEvent, mem_setOf_eq]
  rw [he]
  simp only [stoppedSample,
    stopPath_apply, min_self, excursion_stopPath le_rfl, positiveExitEvent, mem_inter_iff]
  exact and_assoc.symm

theorem stoppedExcursion_probability_le {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {m n : ℕ} (hz : z ∈ coreBox m) (hmn : m ≤ n)
    (M : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    levelLaw P z n (stoppedExcursionEvent z m M ε) ≤
      ENNReal.ofReal ((killedPower 2 z)⁻¹ * (ε ^ 2)⁻¹) * P (positiveExitEvent z m M) := by
  rw [levelLaw, stoppedLocalLaw, Measure.map_apply
    (measurable_stoppedSample (measurable_boxExit (Markov.raw_increment_filtration hP) z _ _ _))
      (measurable_stoppedExcursionEvent hP z m M hε.le)]
  change localLaw P z _ _ _ (stoppedSample (exitLevel z n) ⁻¹' stoppedExcursionEvent z m M ε) ≤ _
  rw [stoppedExcursionEvent_preimage z hmn M ε]
  exact levelLaw_raw_return_bound hP hz hmn M hε

#print axioms stoppedExcursion_probability_le

end CriticalFK.F04.Localization
