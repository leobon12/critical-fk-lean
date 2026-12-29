import CriticalFK.P162Adapters
import CriticalFK.S07StatementsLifetime
import CriticalFK.F04StandardBorel

/-! Transfer the exact surviving-prefix identity from coordinate functions
to the vector J1 carrier, using a measurable rational reconstruction. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08

def rawDecode (f : F04.CoordinatePath) : S07.RawPath :=
  F04.PathSpace.pairEquiv.symm
    (F04.PathSpace.decode (fun q : ℚ => (f (q : ℝ).toNNReal).1),
     F04.PathSpace.decode (fun q : ℚ => (f (q : ℝ).toNNReal).2))

lemma measurable_rawDecode : Measurable rawDecode := by
  apply F04.PathSpace.pairEquiv.symm.measurable.comp
  exact (F04.PathSpace.measurable_decode.comp (Measurable.of_eval fun q =>
      (measurable_pi_apply (q : ℝ).toNNReal).fst)).prodMk
    (F04.PathSpace.measurable_decode.comp (Measurable.of_eval fun q =>
      (measurable_pi_apply (q : ℝ).toNNReal).snd))

lemma rawDecode_cadlag (f : F04.CoordinatePath) (hf : IsCadlag f) :
    (rawDecode f).val = f := by
  have hl := F04.PathSpace.decode_encode
    (⟨fun t => (f t).1, hf.continuous_comp continuous_fst⟩ : F04.PathSpace.ScalarPath)
  have hr := F04.PathSpace.decode_encode
    (⟨fun t => (f t).2, hf.continuous_comp continuous_snd⟩ : F04.PathSpace.ScalarPath)
  change F04.PathSpace.decode (fun q : ℚ => (f (q : ℝ).toNNReal).1) = _ at hl
  change F04.PathSpace.decode (fun q : ℚ => (f (q : ℝ).toNNReal).2) = _ at hr
  unfold rawDecode
  rw [hl, hr]
  rfl

def vectorDecode (f : F04.CoordinatePath) : VectorPath := vectorVersion (rawDecode f)

lemma measurable_vectorDecode : Measurable vectorDecode :=
  P162.measurable_vectorVersion.comp measurable_rawDecode

lemma vectorDecode_cadlag (f : F04.CoordinatePath) (hf : IsCadlag f) (t : ℝ≥0) :
    vectorEval (vectorDecode f) t = f t := by
  rw [vectorDecode, P162.vectorVersion_eval, rawDecode_cadlag f hf]

lemma decoded_prefix (h : ℝ≥0) (w : S07.RawPath) :
    vectorDecode (F04.stoppedPrefix h w.val) = stopVector h (vectorVersion w) := by
  have hc := P162.cadlag_stop w.property h
  ext t i
  have he := vectorDecode_cadlag _ hc t
  rw [P162.stopVector_eval]
  have he' := P162.vectorVersion_eval w (min t h)
  fin_cases i
  · exact (congrArg Prod.fst he).trans (congrArg Prod.fst he').symm
  · exact (congrArg Prod.snd he).trans (congrArg Prod.snd he').symm

lemma decoded_translated_prefix (z : ℝ × ℝ) (h : ℝ≥0) (w : S07.RawPath) :
    vectorDecode (F04.stoppedPrefix h (F04.translatedPath z w)) =
      stopVector h (translateVector z (vectorVersion w)) := by
  have hc : IsCadlag (F04.translatedPath z w) := IsCadlag.const.add w.property
  have hs := P162.cadlag_stop hc h
  ext t i
  have he := vectorDecode_cadlag _ hs t
  rw [P162.stopVector_eval]
  have he' := P162.translateVector_eval z (vectorVersion w) (min t h)
  rw [P162.vectorVersion_eval] at he'
  fin_cases i
  · exact (congrArg Prod.fst he).trans (congrArg Prod.fst he').symm
  · exact (congrArg Prod.snd he).trans (congrArg Prod.snd he').symm

lemma cornerPrefix_eq (h1 : S07.L5_1) {z : ℝ × ℝ}
    (hz : z ∈ F04.positiveQuadrant) (h : ℝ≥0) :
    cornerPrefixLaw z h =
      (S07.rawCauchyLaw.withDensity (F04.survivingDensity z h)).map
        (fun w => stopVector h (translateVector z (vectorVersion w))) := by
  have he := congrArg (fun μ : Measure F04.CoordinatePath => μ.map vectorDecode)
    ((h1.2 z hz).1.2.2.2 h)
  have hc : Measurable (fun v : S07.CornerPath => F04.stoppedPrefix h v.2.val) :=
    Measurable.of_eval fun t => (measurable_pi_apply (min t h)).comp
      (measurable_subtype_coe.comp measurable_snd)
  have hr : Measurable (fun w : S07.RawPath =>
      F04.stoppedPrefix h (F04.translatedPath z w)) :=
    Measurable.of_eval fun t => measurable_const.add
      ((measurable_pi_apply (min t h)).comp measurable_subtype_coe)
  rw [Measure.map_map measurable_vectorDecode hc,
    Measure.map_map measurable_vectorDecode hr] at he
  simpa only [Function.comp_def, decoded_prefix, decoded_translated_prefix, cornerPrefixLaw] using he

#print axioms cornerPrefix_eq
end CriticalFK.P163
