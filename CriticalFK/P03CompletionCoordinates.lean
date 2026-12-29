import CriticalFK.P03CompletionAverage

/-! One Borel completed metric, with both fixed and sampled coordinate rules. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P03
open ST2

local instance coordinatesSphereMetric : MetricSpace Sphere := Lib.CurveBorel.sphMetric
local instance coordinatesSphereCountable : SecondCountableTopology Sphere :=
  Lib.CurveBorel.sph_secondCountable

theorem ae_completionRead_constant (h9 : S01.P2_9)
    (M : HMinusOne → SphereDistance)
    (hc : ∀ᵐ sp ∂stateAndMarks Pcrit, ∀ x y : Sphere,
      M (resampledState sp.1 sp.2).1 (x, y) =
        M sp.1.1 (normalizingMap sp.2 x, normalizingMap sp.2 y)) :
    ∀ᵐ s ∂(Pcrit : Measure State),
      ∀ᵐ p ∂S01.iidSamples 3 (criticalArea s.1), completionRead M (s.1, p) = M s.1 := by
  rw [stateAndMarks_eq_finite] at hc
  have hs := Measure.ae_ae_of_ae_bind
    (P46.measurable_finiteSampleKernel 3).aemeasurable hc
  filter_upwards [hs, h9.2.1.equals_nu] with s hs harea
  rw [harea]
  have ht := ae_of_ae_map measurable_prodMk_left.aemeasurable hs
  exact ht.mono fun p hp => completionRead_eq hp

theorem ae_averagedCompletion_eq (h9 : S01.P2_9)
    (M : HMinusOne → SphereDistance)
    (hc : ∀ᵐ sp ∂stateAndMarks Pcrit, ∀ x y : Sphere,
      M (resampledState sp.1 sp.2).1 (x, y) =
        M sp.1.1 (normalizingMap sp.2 x, normalizingMap sp.2 y)) :
    ∀ᵐ s ∂(Pcrit : Measure State), averagedCompletion criticalArea M s.1 = M s.1 := by
  filter_upwards [ae_completionRead_constant h9 M hc, h9.2.1.equals_nu] with s hs ha
  haveI : IsProbabilityMeasure (criticalArea s.1) := ha ▸ s.2.prop
  apply averagedCompletion_eq
  simpa only [completionSampleLaw, P48.probabilityVersion_coe] using hs

theorem ae_averagedCompletion_coordinate_rule (h9 : S01.P2_9)
    (M : HMinusOne → SphereDistance) (hM : Measurable M)
    (hc : ∀ᵐ sp ∂stateAndMarks Pcrit, ∀ x y : Sphere,
      M (resampledState sp.1 sp.2).1 (x, y) =
        M sp.1.1 (normalizingMap sp.2 x, normalizingMap sp.2 y))
    (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) :
    ∀ᵐ s ∂(Pcrit : Measure State), ∀ x y : Sphere,
      averagedCompletion criticalArea M (recoordinate 2 s.1 f) (x, y) =
        averagedCompletion criticalArea M s.1 (f x, f y) := by
  filter_upwards [ae_completionRead_constant h9 M hc, ae_averagedCompletion_eq h9 M hc,
    h9.2.1.equals_nu, h9.2.1.no_atoms, h9.2.1.coordinate_rule f hf]
    with s hs he ha hn hfarea x y
  haveI : IsProbabilityMeasure (criticalArea s.1) := ha ▸ s.2.prop
  have hp : ∀ᵐ p ∂S01.iidSamples 3 (criticalArea s.1), DistinctMarks p :=
    P48.iidSamples_distinct (criticalArea s.1) hn 3
  rw [averagedCompletion_recoordinate_of_ae hM s.1 f hf hfarea hp (M s.1) hs, he]
  rfl

theorem ae_equal_resampled_rule (h6 : S01.P2_6)
    {M N : HMinusOne → SphereDistance}
    (he : ∀ᵐ s ∂(Pcrit : Measure State), N s.1 = M s.1)
    (hc : ∀ᵐ sp ∂stateAndMarks Pcrit, ∀ x y : Sphere,
      M (resampledState sp.1 sp.2).1 (x, y) =
        M sp.1.1 (normalizingMap sp.2 x, normalizingMap sp.2 y)) :
    ∀ᵐ sp ∂stateAndMarks Pcrit, ∀ x y : Sphere,
      N (resampledState sp.1 sp.2).1 (x, y) =
        N sp.1.1 (normalizingMap sp.2 x, normalizingMap sp.2 y) := by
  have hfirst := he
  rw [← P46.stateAndFiniteMarks_map_fst 3] at hfirst
  rw [stateAndMarks_eq_finite] at hc ⊢
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hfirst,
    ae_resampled_state h6 he, hc] with sp ho hn hc x y
  rw [ho, hn]
  exact hc x y

theorem exists_coordinate_regular_completion
    (h6 : S01.P2_6) (h9 : S01.P2_9) (h10 : S02.L2_10)
    (hcov : S02.C2_15_sample_covariance)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D) :
    ∃ M : HMinusOne → SphereDistance, Measurable M ∧
      (∀ᵐ s ∂(Pcrit : Measure State), ExtendsRegular ξ D s.1 (M s.1)) ∧
      (∀ (f : Sphere ≃ₜ Sphere), IsMobius f →
        ∀ᵐ s ∂(Pcrit : Measure State), ∀ x y : Sphere,
          M (recoordinate 2 s.1 f) (x, y) = M s.1 (f x, f y)) ∧
      (∀ᵐ sp ∂stateAndMarks Pcrit, ∀ x y : Sphere,
        M (resampledState sp.1 sp.2).1 (x, y) =
          M sp.1.1 (normalizingMap sp.2 x, normalizingMap sp.2 y)) := by
  obtain ⟨M, hM, hm⟩ := exists_measurable_regular_completion h6 h9 h10 hcov ξ D hD
  have hc := ae_regular_completion_resampled h6 h9 h10 hcov ξ D hD M hm
  have he := ae_averagedCompletion_eq h9 M hc
  refine ⟨averagedCompletion criticalArea M,
    measurable_averagedCompletion h9.2.1.measurable_area hM, ?_,
    ae_averagedCompletion_coordinate_rule h9 M hM hc, ae_equal_resampled_rule h6 he hc⟩
  filter_upwards [he, hm] with s he hm
  rwa [he]

end CriticalFK.P03
