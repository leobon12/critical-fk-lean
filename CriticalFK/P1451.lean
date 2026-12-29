import CriticalFK.P1451Law
import CriticalFK.P1451Ring
import CriticalFK.P1451Small
import CriticalFK.P568Plan

/-! P1451: `P568.Gap2`, the fields of an ordinary extraction compared with the prototype pair, in both directions. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1451
open I01 P568

theorem field_comparison (h : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hB : P705.BothColours) {Ω : Type} [MeasurableSpace Ω]
    {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) :
    IsProbabilityMeasure (fieldLaw x) ∧ LocalAC (fieldLaw x) ∧
    ∀ ε : ℝ, 0 < ε → ∃ q : ℝ, 0 < q ∧
      ∀ f : S15.LocalPair shellWindow → ℝ≥0∞, Measurable f →
        (∫⁻ ω, (1 - f (prototype (ordinaryFields x ω))) ∂ordinaryFieldLaw x) ≤ ENNReal.ofReal q →
        (∫⁻ t, (1 - f t) ∂S15.prototypePairLaw shellWindow 5) ≤ ENNReal.ofReal ε := by
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of h hU).1
  have : IsProbabilityMeasure x.law := hx.2.1
  have mF := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  have hO : IsProbabilityMeasure (ordinaryFieldLaw x) := by
    rw [P705.ordinaryFieldLaw_painted x hx.2.2.2.1]; infer_instance
  have hF : IsProbabilityMeasure (fieldLaw x) := (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).2 hO
  obtain ⟨c1, c2⟩ := ordinary_class h hU hB hx
  have mP : Measurable prototype := P519.zoomPair_measurable shellWindow 10 one_pos 0
  refine ⟨hF, fun W R _ hK hR => (c1.map (P589.localFields_measurable W)).trans (P1604.window_ac hK hR), fun ε hε => ?_⟩
  have : IsProbabilityMeasure (S15.exteriorGauge 5) := P342.exterior_prob 5
  have : IsProbabilityMeasure (S15.prototypePairLaw shellWindow 5) :=
    (Measure.isProbabilityMeasure_map_iff (P342.measurable_gaugePair shellWindow).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((fieldLaw x).map prototype) :=
    (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).2 hF
  have hac : S15.prototypePairLaw shellWindow 5 ≪ (fieldLaw x).map prototype := proto_ac.trans (c2.map mP)
  obtain ⟨q, hq, H⟩ := uniform_small hac hε
  refine ⟨q, hq, fun f hf hb => H f hf ?_⟩
  have hg : Measurable fun t => 1 - f t := measurable_const.sub hf
  rwa [lintegral_map hg mP, fieldLaw,
    lintegral_map (show Measurable fun a => 1 - f (prototype a) from hg.comp mP) mF]

/-- **`P568.Gap2`.** The two hypotheses of `P568.Gap2` itself are not used. -/
theorem Gap2_of (h : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hX : CriticalFK.I01.WholeWallExhaustion) : CriticalFK.P568.Gap2 :=
  fun _ _ _ _ _ x => field_comparison h h6.1 (P705.BothColours_of h h9 h6 hX) x.property.1

end CriticalFK.P1451
#print axioms CriticalFK.P568.Gap2
#print axioms CriticalFK.P1451.Gap2_of
