import CriticalFK.P163PathWeights
import CriticalFK.P163WeightedTransfer
import CriticalFK.P163CornerDensity
import CriticalFK.P163SequenceLaws

/-! The localized, unnormalized surviving path laws converge on every test
set specified in the skeleton. No assertion about terminal times is used. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08

theorem localized_of (h1 : S08.E5_1) (h2 : S08.L5_10e)
    (h3 : S07.L5_1) (h4 : S08.L5_10b) : LocalizedLengthConvergence := by
  intro P b z hs h δ M A hA
  letI : PseudoMetricSpace VectorPath := PseudoEMetricSpace.toPseudoMetricSpace
    (fun x y => ne_top_of_le_ne_top ENNReal.one_ne_top
      (GMCTilings.CadlagPath.edist_le_one x y))
  have hz : z ∈ F04.positiveQuadrant := ⟨hs.2.2.1, hs.2.2.2.1⟩
  have hδ := hA.2.1
  have hM := hA.2.2.1
  have hmeas := hA.2.2.2.1
  have hbox := hA.2.2.2.2.1
  have hfront := hA.2.2.2.2.2
  let μ : ℕ → Measure VectorPath := fun n =>
    (rawWordLaw S03.cStar S03.f S03.gTilde ⌊F05.peelingTime (P n) * (h : ℝ)⌋₊).map
      (scaledWordPath (P n) (scaledStart (P n) (b n)))
  let ν : Measure VectorPath := (rawLimitLaw z).map (stopVector h)
  let := h2.1
  let := rawLimit_probability h3 z
  have hμprob : ∀ n, IsProbabilityMeasure (μ n) := by
    intro n
    dsimp [μ]
    rw [raw_prefix_law h2 (hs.1 n)]
    infer_instance
  let := hμprob
  have hνprob : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let := hνprob
  have hw : S03.WeakLimit μ ν := raw_stopped_weak h2 h3 hs.1 hs.2.1
    (hs.2.2.2.2.1.prodMk_nhds hs.2.2.2.2.2) h
  have hd : ∀ n, (peelingPathLaw (P n) (b n) h).restrict A =
      ((μ n).restrict A).withDensity (pathLikelihood (P n) (b n) h) :=
    fun n => peelingPath_density h1 (hs.1 n) (b n) h hδ hmeas hbox
  have he : (cornerPrefixLaw z h).restrict A =
      (ν.restrict A).withDensity (cornerPathDensity z h) :=
    cornerPrefix_density h3 hz hδ hmeas hbox
  have hcprob : IsProbabilityMeasure (S07.cornerLaw z) := (h3.2 z hz).1.1
  let := hcprob
  have hcfin : IsFiniteMeasure (cornerPrefixLaw z h) := by
    unfold cornerPrefixLaw
    infer_instance
  let := hcfin
  refine ⟨fun n => ?_, inferInstance, fun F => ?_⟩
  · let := peelingPath_finite h4 (P n) (b n) h
    infer_instance
  · obtain ⟨C, hC, hb⟩ := path_likelihood_bound h2 hs hδ hM
    have ht := weighted_test_limit hw hmeas (raw_frontier_null h3 hz hδ hbox hfront)
      (fun n => measurable_pathLikelihood (P n) (b n) h)
      (measurable_cornerPathDensity z h)
      (fun n p => ENNReal.ofReal_lt_top) (fun p => ENNReal.ofReal_lt_top)
      hC.le (hb.mono fun n hn p hp => hn p (hbox hp))
      (show ∀ᵐ x ∂ν, x ∈ A → ∀ y : ℕ → VectorPath, Tendsto y atTop (𝓝 x) →
        Tendsto (fun n => (pathLikelihood (P n) (b n) h (y n)).toReal) atTop
          (𝓝 (cornerPathDensity z h x).toReal) from ?_) F
    · simpa only [hd, he] using ht
    · filter_upwards [rawStopped_ae_eval_continuous h3 z h] with x hx
      intro ha y hy
      have hp := hbox ha
      have hl : 0 < x h 0 := hδ.trans_le (hp h le_rfl 0).1
      have hr : 0 < x h 1 := hδ.trans_le (hp h le_rfl 1).1
      simpa only [cornerPathDensity, ENNReal.toReal_ofReal (sq_nonneg _)] using
        path_likelihood_limit h2 hs (hx.tendsto.comp hy) hl hr

#print axioms localized_of
end CriticalFK.P163
