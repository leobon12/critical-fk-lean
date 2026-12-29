import CriticalFK.P163Compact
import CriticalFK.P163CornerPrefix
import CriticalFK.F04ProcessFacts

/-! Positive stopped paths really survive past the cut. The strict inequality
uses right continuity at the cut and is not inferred from a finite lifetime. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08

lemma exit_gt_of_positive_prefix {f : F04.CoordinatePath} (hf : IsCadlag f)
    (h : ℝ≥0) (hp : ∀ t ≤ h, f t ∈ F04.positiveQuadrant) :
    (h : ℝ≥0∞) < F04.quadrantExit f := by
  have hopen : IsOpen F04.positiveQuadrant :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)
  have hr := (hf.isRightContinuous h).eventually (hopen.mem_nhds (hp h le_rfl))
  obtain ⟨s, hs, hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  apply (ENNReal.coe_lt_coe.mpr hs).trans_le
  apply le_iInf
  intro t
  apply ENNReal.coe_le_coe.mpr
  by_contra ht
  have ht' : t.val < s := lt_of_not_ge ht
  apply t.property
  rcases le_or_gt t.val h with ht | ht
  · exact hp _ ht
  · exact hmem ⟨ht, ht'⟩

def rawStopped (z : ℝ × ℝ) (h : ℝ≥0) (w : S07.RawPath) : VectorPath :=
  stopVector h (translateVector z (vectorVersion w))

lemma measurable_rawStopped (z : ℝ × ℝ) (h : ℝ≥0) : Measurable (rawStopped z h) :=
  (P162.measurable_stopVector h).comp
    ((P162.measurable_translateVector z).comp P162.measurable_vectorVersion)

lemma rawStopped_eval (z : ℝ × ℝ) (h : ℝ≥0) (w : S07.RawPath) (t : ℝ≥0) :
    vectorEval (rawStopped z h w) t = z + w.val (min t h) := by
  change vectorEval (stopVector h (translateVector z (vectorVersion w))) t = _
  have he : vectorEval (stopVector h (translateVector z (vectorVersion w))) t =
      vectorEval (translateVector z (vectorVersion w)) (min t h) := by
    simp only [vectorEval, P162.stopVector_eval]
  rw [he, P162.translateVector_eval, P162.vectorVersion_eval]

lemma rawStoppedLaw (z : ℝ × ℝ) (h : ℝ≥0) :
    S07.rawCauchyLaw.map (rawStopped z h) = (rawLimitLaw z).map (stopVector h) := by
  unfold rawLimitLaw rawVectorLaw
  rw [Measure.map_map (P162.measurable_translateVector z) P162.measurable_vectorVersion,
    Measure.map_map (P162.measurable_stopVector h)
      ((P162.measurable_translateVector z).comp P162.measurable_vectorVersion)]
  rfl

lemma raw_survives_on_compact {z : ℝ × ℝ} {h : ℝ≥0} {δ M : ℝ} (hδ : 0 < δ)
    (w : S07.RawPath) (hw : CompactSurvival h δ M (rawStopped z h w)) :
    (h : ℝ≥0∞) < F04.quadrantExit (F04.translatedPath z w) := by
  apply exit_gt_of_positive_prefix (IsCadlag.const.add w.property)
  intro t ht
  have he := rawStopped_eval z h w t
  rw [min_eq_left ht] at he
  have hl := (hw t ht 0).1
  have hr := (hw t ht 1).1
  have hel := congrArg Prod.fst he
  have her := congrArg Prod.snd he
  simp only [vectorEval] at hel her
  exact ⟨by change 0 < (z + w.val t).1; rw [← hel]; linarith,
    by change 0 < (z + w.val t).2; rw [← her]; linarith⟩

lemma raw_survives_on_closure {z : ℝ × ℝ} {h : ℝ≥0} {δ M : ℝ}
    (hδ : 0 < δ) {A : Set VectorPath}
    (ha : A ⊆ {p | CompactSurvival h δ M p}) (w : S07.RawPath)
    (hw : rawStopped z h w ∈ closure A)
    (hc : ContinuousAt (fun t => rawStopped z h w t) h) :
    (h : ℝ≥0∞) < F04.quadrantExit (F04.translatedPath z w) := by
  have hb := compact_closure_values ha hw hc
  apply exit_gt_of_positive_prefix (IsCadlag.const.add w.property)
  intro t ht
  have he := rawStopped_eval z h w t
  rw [min_eq_left ht] at he
  have hel := congrArg Prod.fst he
  have her := congrArg Prod.snd he
  simp only [vectorEval] at hel her
  exact ⟨by change 0 < (z + w.val t).1; rw [← hel]; exact hδ.trans_le (hb t ht 0).1,
    by change 0 < (z + w.val t).2; rw [← her]; exact hδ.trans_le (hb t ht 1).1⟩

#print axioms raw_survives_on_closure
end CriticalFK.P163
