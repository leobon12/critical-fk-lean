import CriticalFK.P163Density
import CriticalFK.P163Survival
import CriticalFK.P163RawStopping
import CriticalFK.F04ExitMeasurability

/-! Local absolute continuity, including transfer of the continuity-set
condition from the corner law to the raw Cauchy law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08

def cornerPathDensity (z : ℝ × ℝ) (h : ℝ≥0) (p : VectorPath) : ℝ≥0∞ :=
  ENNReal.ofReal (((z.1 + z.2) / (p h 0 + p h 1)) ^ 2)

lemma measurable_cornerPathDensity (z : ℝ × ℝ) (h : ℝ≥0) :
    Measurable (cornerPathDensity z h) := by
  have hl := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.comp
    (GMCTilings.CadlagPath.measurable_eval h)
  have hr := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable.comp
    (GMCTilings.CadlagPath.measurable_eval h)
  exact ((measurable_const.div (hl.add hr)).pow_const 2).ennreal_ofReal

lemma survivingDensity_eq {z : ℝ × ℝ} {h : ℝ≥0} {w : S07.RawPath}
    (hs : (h : ℝ≥0∞) < F04.quadrantExit (F04.translatedPath z w)) :
    F04.survivingDensity z h w = cornerPathDensity z h (rawStopped z h w) := by
  have hp := F04.mem_quadrant_before_exit hs
  have he := rawStopped_eval z h w h
  simp only [min_self, vectorEval] at he
  have hl := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  dsimp at hl hr
  rw [F04.survivingDensity, if_pos hs, F04.cornerH, if_pos hp]
  unfold cornerPathDensity
  rw [hl, hr]
  congr 1
  dsimp [F04.translatedPath]
  simp only [div_eq_mul_inv, one_mul, mul_pow, inv_pow]

lemma cornerPrefix_density (h1 : S07.L5_1) {z : ℝ × ℝ}
    (hz : z ∈ F04.positiveQuadrant) {h : ℝ≥0} {δ M : ℝ} (hδ : 0 < δ)
    {A : Set VectorPath} (hA : MeasurableSet A)
    (ha : A ⊆ {p | CompactSurvival h δ M p}) :
    (cornerPrefixLaw z h).restrict A =
      (((rawLimitLaw z).map (stopVector h)).restrict A).withDensity (cornerPathDensity z h) := by
  rw [cornerPrefix_eq h1 hz, ← rawStoppedLaw]
  exact map_with_density_on _ (measurable_rawStopped _ _)
    (measurable_cornerPathDensity _ _) hA
    (fun w hw => survivingDensity_eq (raw_survives_on_compact hδ w (ha hw)))

lemma rawStopped_continuousAt (z : ℝ × ℝ) (h : ℝ≥0) (w : S07.RawPath)
    (hc : ContinuousAt w.val h) : ContinuousAt (fun t => rawStopped z h w t) h := by
  have he : (fun t => rawStopped z h w t) =
      fun t => P162.pairVector (z + w.val (min t h)) := by
    funext t
    rw [P162.vector_eq_pair, rawStopped_eval]
  rw [he]
  have hm : ContinuousAt (fun t : ℝ≥0 => min t h) h :=
    continuousAt_id.min continuousAt_const
  have hw : ContinuousAt (fun t => w.val (min t h)) h :=
    ContinuousAt.comp (g := w.val) (f := fun t : ℝ≥0 => min t h)
      (by simpa only [min_self] using hc) hm
  exact P162.continuous_pairVector.continuousAt.comp (continuousAt_const.add hw)

lemma raw_frontier_null (h1 : S07.L5_1) {z : ℝ × ℝ}
    (hz : z ∈ F04.positiveQuadrant) {h : ℝ≥0} {δ M : ℝ} (hδ : 0 < δ)
    {A : Set VectorPath} (ha : A ⊆ {p | CompactSurvival h δ M p})
    (hnull : cornerPrefixLaw z h (frontier A) = 0) :
    ((rawLimitLaw z).map (stopVector h)) (frontier A) = 0 := by
  let := h1.1.1
  have hs : MeasurableSet (frontier A) := isClosed_frontier.measurableSet
  have hd := F04.aemeasurable_survivingDensity S07.rawCauchyLaw z h
  have hn : ∀ᵐ w ∂S07.rawCauchyLaw.withDensity (F04.survivingDensity z h),
      rawStopped z h w ∉ frontier A := by
    rw [cornerPrefix_eq h1 hz] at hnull
    have hm := measure_eq_zero_iff_ae_notMem.mp hnull
    exact ae_of_ae_map (measurable_rawStopped z h).aemeasurable hm
  rw [ae_withDensity_iff' hd] at hn
  have hn' : ∀ᵐ w ∂S07.rawCauchyLaw, rawStopped z h w ∉ frontier A := by
    filter_upwards [hn, F04.Markov.raw_ae_continuousAt h1.1 h] with w hn hc
    intro hw
    have hs := raw_survives_on_closure hδ ha w (frontier_subset_closure hw)
      (rawStopped_continuousAt z h w hc)
    have hp := F04.mem_quadrant_before_exit hs
    have hpos : F04.survivingDensity z h w ≠ 0 := by
      rw [F04.survivingDensity, if_pos hs, F04.cornerH, if_pos hp]
      apply ne_of_gt
      apply ENNReal.ofReal_pos.mpr
      have hz' : 0 < z.1 + z.2 := add_pos hz.1 hz.2
      have hp' : 0 < (F04.translatedPath z w h).1 + (F04.translatedPath z w h).2 :=
        add_pos hp.1 hp.2
      positivity
    exact hn hpos hw
  rw [← rawStoppedLaw, Measure.map_apply (measurable_rawStopped z h) hs]
  exact measure_eq_zero_iff_ae_notMem.mpr hn'

lemma rawStopped_ae_eval_continuous (h1 : S07.L5_1) (z : ℝ × ℝ) (h : ℝ≥0) :
    ∀ᵐ p ∂(rawLimitLaw z).map (stopVector h),
      ContinuousAt (fun q : VectorPath => q h) p := by
  rw [← rawStoppedLaw]
  apply (ae_map_iff (measurable_rawStopped z h).aemeasurable
    (measurableSet_of_continuousAt (fun q : VectorPath => q h))).mpr
  filter_upwards [F04.Markov.raw_ae_continuousAt h1.1 h] with w hw
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro y hy
  exact tendsto_vector_eval hy (rawStopped_continuousAt z h w hw)

#print axioms cornerPrefix_density
#print axioms raw_frontier_null
#print axioms rawStopped_ae_eval_continuous
end CriticalFK.P163
