import CriticalFK.F04ProcessFacts
import MoT.Sec02Def
import MoT.Pf.S18_N7ma

/-! # Measurability of the actual first exit.

The hitting set includes the axes. A measurable projection along the time
coordinate gives null measurability without replacing actual hits by near hits
or by hits of left limits.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04

theorem measurable_cadlag_evaluation :
    Measurable (fun p : CadlagPath × ℝ≥0 => p.1.val p.2) := MoT.Lev.measurable_cadEval

theorem measurableSet_positiveQuadrant : MeasurableSet positiveQuadrant :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)

theorem aemeasurable_quadrantExit (P : Measure CadlagPath) [SFinite P] (z : ℝ × ℝ) :
    AEMeasurable (fun w => quadrantExit (translatedPath z w)) P := by
  have hn : NullMeasurable (fun w => quadrantExit (translatedPath z w)) P := by
    apply measurable_of_Iio
    intro a
    have he : {w : CadlagPath | quadrantExit (translatedPath z w) < a} =
        {w | ∃ t : ℝ≥0, (t : ℝ≥0∞) < a ∧ translatedPath z w t ∉ positiveQuadrant} := by
      ext w
      simp only [quadrantExit, iInf_lt_iff, Subtype.exists, mem_ofPred_eq, exists_prop]
      exact exists_congr fun t => and_comm
    change NullMeasurableSet {w : CadlagPath | quadrantExit (translatedPath z w) < a} P
    rw [he]
    apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) P
      (E := {p : CadlagPath × ℝ≥0 |
        (p.2 : ℝ≥0∞) < a ∧ translatedPath z p.1 p.2 ∉ positiveQuadrant})
    have hm : Measurable (fun p : CadlagPath × ℝ≥0 => translatedPath z p.1 p.2) :=
      measurable_const.add measurable_cadlag_evaluation
    exact (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd) measurable_const).inter
      (hm measurableSet_positiveQuadrant).compl
  exact hn.aemeasurable

theorem measurable_cornerH : Measurable cornerH := by
  apply Measurable.ite measurableSet_positiveQuadrant
  · fun_prop
  · exact measurable_const

theorem aemeasurable_survivingDensity (P : Measure CadlagPath) [SFinite P]
    (z : ℝ × ℝ) (t : ℝ≥0) : AEMeasurable (survivingDensity z t) P := by
  have hm : Measurable (fun w : CadlagPath =>
      ENNReal.ofReal ((z.1 + z.2) ^ 2 * cornerH (translatedPath z w t))) :=
    ((measurable_cornerH.comp ((measurable_pi_apply t).comp (measurable_translatedPath z))).const_mul
      _).ennreal_ofReal
  have he : survivingDensity z t =
      {w : CadlagPath | (t : ℝ≥0∞) < quadrantExit (translatedPath z w)}.indicator
        (fun w => ENNReal.ofReal ((z.1 + z.2) ^ 2 * cornerH (translatedPath z w t))) := by
    funext w
    by_cases h : (t : ℝ≥0∞) < quadrantExit (translatedPath z w) <;> simp [survivingDensity, h]
  rw [he]
  exact (aemeasurable_indicator_iff₀
    (nullMeasurableSet_lt aemeasurable_const (aemeasurable_quadrantExit P z))).mpr hm.aemeasurable

#print axioms aemeasurable_quadrantExit
#print axioms aemeasurable_survivingDensity

end CriticalFK.F04
