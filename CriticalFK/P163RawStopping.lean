import CriticalFK.P163Stopping
import CriticalFK.P163WeakTransfer
import CriticalFK.P163FinitePath
import CriticalFK.S07StatementsLifetime
import CriticalFK.F04ExpectationContinuity

/-! The stopped iid path law, with deterministic cuts justified by the
absence of fixed jumps of the Cauchy process. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08

lemma rawLimit_probability (h1 : S07.L5_1) (z : ℝ × ℝ) :
    IsProbabilityMeasure (rawLimitLaw z) := by
  let := h1.1.1
  unfold rawLimitLaw rawVectorLaw
  infer_instance

lemma rawLimit_ae_stop_continuous (h1 : S07.L5_1) (z : ℝ × ℝ) (h : ℝ≥0) :
    ∀ᵐ p ∂rawLimitLaw z, ContinuousAt (stopVector h) p := by
  unfold rawLimitLaw rawVectorLaw
  rw [Measure.map_map (P162.measurable_translateVector z) P162.measurable_vectorVersion]
  apply (ae_map_iff
    ((P162.measurable_translateVector z).comp P162.measurable_vectorVersion).aemeasurable
    (measurableSet_of_continuousAt (stopVector h))).mpr
  filter_upwards [F04.Markov.raw_ae_continuousAt h1.1 h] with w hw
  apply continuousAt_stopVector
  have he : (fun t => translateVector z (vectorVersion w) t) =
      (fun t => P162.pairVector (z + w.val t)) := by
    funext t
    rw [P162.vector_eq_pair, P162.translateVector_eval, P162.vectorVersion_eval]
  rw [Function.comp_apply, he]
  exact P162.continuous_pairVector.continuousAt.comp (continuousAt_const.add hw)

theorem raw_stopped_weak (h1 : S08.L5_10e) (h2 : S07.L5_1)
    {P : ℕ → ℝ} (hP : ∀ n, 1 < P n) (hPtop : Tendsto P atTop atTop)
    {z : ℕ → ℝ × ℝ} {z₀ : ℝ × ℝ} (hz : Tendsto z atTop (𝓝 z₀))
    (h : ℝ≥0) :
    S03.WeakLimit (fun n =>
      (rawWordLaw S03.cStar S03.f S03.gTilde ⌊F05.peelingTime (P n) * (h : ℝ)⌋₊).map
        (scaledWordPath (P n) (z n)))
      ((rawLimitLaw z₀).map (stopVector h)) := by
  letI : PseudoMetricSpace VectorPath := PseudoEMetricSpace.toPseudoMetricSpace
    (fun x y => ne_top_of_le_ne_top ENNReal.one_ne_top
      (GMCTilings.CadlagPath.edist_le_one x y))
  let := h1.1
  let := rawLimit_probability h2 z₀
  have hw := h1.2.2.2.2.1 P hP hPtop z z₀ hz
  have ht := weak_map_ae_continuous hw (P162.measurable_stopVector h)
    (rawLimit_ae_stop_continuous h2 z₀ h)
  simpa only [raw_prefix_law h1 (hP _)] using ht

#print axioms raw_stopped_weak
end CriticalFK.P163
