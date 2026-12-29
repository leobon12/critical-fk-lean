import AlmostSureLFPP.ExqCouple
import SupercriticalLQGUniqueness.B2.PfeAxioms.HeatVersionMeasurable
import SupercriticalLQGUniqueness.B2.PfeAxioms.NormalizedCanonicalModel
import SupercriticalLQGUniqueness.Uniqueness.Toolkit.FieldTranslations

noncomputable section
open MeasureTheory Filter Set Topology
namespace CriticalFK.P383
open PositiveQMetric AlmostSureLFPP.Exq
open HigherDimLQGMetric (normLGFLaw)
open LQGMetric (DistC normGFFLaw heatMollify)
open SupercriticalLQGUniqueness

/-- Continuous heat versions have the canonical law. The final identity also
records the finite random constant caused by changing the pinning convention. -/
theorem heat_law_transfer {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → DistC)
    (hh : IsNormalizedWholePlaneGFF h μ) {ε : ℝ} (hε : 0 < ε)
    (X : Ω → C(ℂ, ℝ)) (hX : IsHeatSmoothing μ h ⟨ε, hε⟩ X) :
    ∃ Z : Distribution 2 → C(ℂ, ℝ), Measurable Z ∧
      μ.map X = (normLGFLaw 2).map Z ∧
      ∀ᵐ g ∂normLGFLaw 2, ∀ z : ℂ,
        Z g z = heatMollify ε (toC g) z - LQGMetric.circleAvg (toC g) 1 0 := by
  have hm : Measurable (fun g : DistC => heatMollify ε g) :=
    measurable_pi_iff.mpr fun z => LQGMetric.measurable_heatMollify_left ε z
  obtain ⟨Y, hYm, hY⟩ := B2.PfeAxioms.exists_measurable_continuous_real_version
    normGFFLaw (fun g : DistC => heatMollify ε g) hm
    (LQGMetric.LFPP.ae_continuous_heatMollify_normGFFLaw hε.ne')
  have hcan := B2.PfeAxioms.normalized_canonical_model.2
  have hmap : μ.map h = normGFFLaw := by
    simpa using map_eq_of_candidate_normalized hh hcan
  have hpin : (normLGFLaw 2).map pin = normGFFLaw := by
    simpa using map_eq_of_candidate_normalized isNormalized_pin hcan
  have hYh : ∀ᵐ ω ∂μ, (Y (h ω) : ℂ → ℝ) = heatMollify ε (h ω) :=
    ae_of_ae_map hh.1.measurable.aemeasurable (hmap.symm ▸ hY)
  have hYpin : ∀ᵐ g ∂normLGFLaw 2,
      (Y (pin g) : ℂ → ℝ) = heatMollify ε (pin g) :=
    ae_of_ae_map isNormalized_pin.1.measurable.aemeasurable (hpin.symm ▸ hY)
  have hXe := B2.DG20Pt.dg20_heat_smoothing_ae_heatMollify μ h hh ⟨ε, hε⟩ X hX
  have heq : X =ᵐ[μ] Y ∘ h := by
    filter_upwards [hXe, hYh] with ω h1 h2
    ext z
    exact (h1 z).trans (congrFun h2 z).symm
  refine ⟨Y ∘ pin, hYm.comp isNormalized_pin.1.measurable, ?_, ?_⟩
  · rw [Measure.map_congr heq, ← Measure.map_map hYm hh.1.measurable,
      hmap, ← Measure.map_map hYm isNormalized_pin.1.measurable, hpin]
  · have hwhole := isWholePlaneGFF_toC isNormalizedLGF_id.1
    filter_upwards [hYpin, hwhole.ae_tendstoLocallyUniformly_heatMollify ε hε.ne']
      with g h1 h2 z
    have h3 := LQGMetric.DFGPS.heatMollify_addConst_of_tendsto hε.ne'
      ((tendstoLocallyUniformlyOn_univ.2 h2.1).tendsto_at (mem_univ z))
      (-LQGMetric.circleAvg (toC g) 1 0)
    change Y (pin g) z = _
    rw [congrFun h1 z, sub_eq_add_neg]
    exact h3

end CriticalFK.P383
