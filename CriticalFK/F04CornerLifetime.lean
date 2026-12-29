import CriticalFK.F04GluedRegularity
import CriticalFK.F04SequencePrefix
import CriticalFK.F04CadlagLaw
import CriticalFK.F04RawCauchy

/-! # Lemma 5.1: the corner transform and its finite lifetime. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04
open CriticalFK.F04.Localization

theorem corner_lifetime_for_raw {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    ∃ Q : Measure LifetimePath, IsCornerTransform P z Q ∧
      (∀ᵐ v ∂Q, ApproachesCorner v) ∧
      (∫⁻ v, v.1 ∂Q) ≤ ENNReal.ofReal ((z.1 + z.2) / 2) := by
  obtain ⟨N, hN⟩ := exists_initial_coreBox hz
  obtain ⟨Q, hQ, hmarg, hcompat⟩ := exists_local_path_sequence hP hN
  letI := hQ
  letI := hP.1
  have hsupport := sequence_supported hP hN hmarg
  have hfinite := sequenceLifetime_finite hP hN hmarg hcompat
  have htail := sequence_vanishingTail hP hN hmarg hcompat
  have hcadlag : ∀ᵐ v ∂Q, IsCadlag (gluedCoordinates z v) := by
    filter_upwards [hcompat, hsupport, hfinite, htail] with v hv hs hf ht
    exact Compatible.glued_cadlag hv hs hf ht
  obtain ⟨φ, hφ, heφ⟩ := CanonicalLaw.cadlag_version (measurable_gluedCoordinates z) hcadlag
  let Ψ : (ℕ → StoppedPath) → LifetimePath := fun v => (sequenceLifetime v, φ v)
  have hΨ : Measurable Ψ := measurable_sequenceLifetime.prodMk hφ
  have hprob : IsProbabilityMeasure (Q.map Ψ) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).mpr inferInstance
  refine ⟨Q.map Ψ, ⟨hprob, aemeasurable_quadrantExit P z, ?_, ?_⟩, ?_, ?_⟩
  · apply ThickPoints.Ha.ae_map_of_ae hΨ
    filter_upwards [hcompat, hsupport, hfinite, heφ] with v hv hs hf he
    change (φ v).val 0 = z ∧ 0 < sequenceLifetime v ∧ sequenceLifetime v < ⊤ ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < sequenceLifetime v → (φ v).val t ∈ positiveQuadrant) ∧
      (∀ t : ℝ≥0, sequenceLifetime v ≤ (t : ℝ≥0∞) → (φ v).val t = 0)
    rw [he]
    exact ⟨Compatible.gluedCoordinates_initial hv hs, Compatible.lifetime_pos hv hs, hf,
      fun t ht => Compatible.gluedCoordinates_positive hv hs ht,
      fun t ht => gluedCoordinates_after ht⟩
  · intro t
    ext B hB
    have hB' := measurable_lifetime_prefix t hB
    have hS : MeasurableSet {v : LifetimePath | (t : ℝ≥0∞) < v.1} :=
      measurableSet_lt measurable_const measurable_fst
    have hraw : Measurable (fun w : CadlagPath => stoppedPrefix t (translatedPath z w)) :=
      measurable_prefixRead z t
    rw [Measure.map_apply (measurable_lifetime_prefix t) hB, Measure.restrict_apply hB',
      Measure.map_apply hΨ (hB'.inter hS),
      Measure.map_apply hraw hB]
    have he : Ψ ⁻¹' ((fun v : LifetimePath => stoppedPrefix t v.2.val) ⁻¹' B ∩
        {v | (t : ℝ≥0∞) < v.1}) =ᵐ[Q]
        {v | (t : ℝ≥0∞) < sequenceLifetime v ∧ stoppedPrefix t (gluedCoordinates z v) ∈ B} := by
      filter_upwards [heφ] with v hv
      simp only [mem_preimage, mem_inter_iff, mem_setOf_eq, Ψ, hv, and_comm]
    rw [measure_congr he]
    exact sequence_prefix_event hP hN hmarg hcompat t hB
  · apply ThickPoints.Ha.ae_map_of_ae hΨ
    filter_upwards [hcompat, hsupport, hfinite, htail, heφ] with v hv hs hf ht he
    change Tendsto (fun t => ((φ v).val t).1 + ((φ v).val t).2)
      (𝓝[<] (sequenceLifetime v).toNNReal) (𝓝 0)
    rw [he]
    have h := Compatible.glued_tendsto_corner hv hs hf ht
    have hsum : Continuous (fun p : ℝ × ℝ => p.1 + p.2) := continuous_fst.add continuous_snd
    simpa only [Prod.fst_zero, Prod.snd_zero, add_zero, Function.comp_def] using
      (hsum.tendsto (0 : ℝ × ℝ)).comp h
  · rw [lintegral_map measurable_fst hΨ]
    exact sequenceLifetime_bound hP hN hmarg hcompat

theorem corner_lifetime {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    ∃ (P : Measure CadlagPath) (Q : Measure LifetimePath),
      IsCauchyPairLaw P ∧ IsCornerTransform P z Q ∧
      (∀ᵐ v ∂Q, ApproachesCorner v) ∧
      (∫⁻ v, v.1 ∂Q) ≤ ENNReal.ofReal ((z.1 + z.2) / 2) := by
  obtain ⟨P, hP⟩ := raw_cauchy_exists
  obtain ⟨Q, hQ, hc, hm⟩ := corner_lifetime_for_raw hP hz
  exact ⟨P, Q, hP, hQ, hc, hm⟩

#print axioms corner_lifetime_for_raw
#print axioms corner_lifetime

end CriticalFK.F04
