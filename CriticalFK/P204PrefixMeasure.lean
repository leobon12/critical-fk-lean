import CriticalFK.P204ArmMeas
import CriticalFK.P204Windows
import CriticalFK.P204Kernels
import IGBlueprint.Lib.CurveMeasCore

/-! Measurability and finite windows of the retained stopped record. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P204
open S10

theorem arcRemainder_aemeasurable_of (h : U6_1b) (p : Bool) (B : Window)
    (hB : ArcEnumerator B (arcEnumeration B)) :
    AEMeasurable arcRemainder (arcCampbell p B) := by
  apply complementaryArm_aemeasurable _ measurable_fst.snd
    (P206.measurable_arcCode.fst.comp measurable_snd)
  filter_upwards [arcCampbell_supported_of h p B hB] with x hx
  exact ⟨hx.1, hx.2.1.2.2.1⟩

theorem extendedArcData_aemeasurable {μ : Measure ArcSample}
    (h : AEMeasurable arcRemainder μ) {S : PrefixStop} (hS : S.Valid) :
    AEMeasurable (fun x => extendedArcData x S) μ := by
  have ha : Measurable (fun x : ArcSample => x.2.arc) :=
    P206.measurable_arcCode.fst.comp measurable_snd
  have hl : Measurable (fun x : ArcSample => x.2.level) :=
    P206.measurable_arcCode.snd.comp measurable_snd
  exact P206.measurable_arcDecode.comp_aemeasurable
    ((Lib.CurveMeas.measurable_join.comp_aemeasurable
      (ha.aemeasurable.prodMk (hS.2.1.comp_aemeasurable h))).prodMk hl.aemeasurable)

theorem arcPrefixRecord_aemeasurable {μ : Measure ArcSample}
    (h : AEMeasurable arcRemainder μ) {S : PrefixStop} (hS : S.Valid) :
    AEMeasurable (fun x => arcPrefixRecord x S) μ :=
  measurable_snd.aemeasurable.prodMk (extendedArcData_aemeasurable h hS)

theorem measurableSet_prefix_live {S : PrefixStop} (hS : S.Valid) :
    MeasurableSet S.live :=
  hS.1.inter (measurableSet_eq_fun hS.2.1 measurable_id).compl

theorem nullMeasurableSet_arc_live {μ : Measure ArcSample}
    (h : AEMeasurable arcRemainder μ) {S : PrefixStop} (hS : S.Valid) :
    NullMeasurableSet {x | arcRemainder x ∈ S.live} μ :=
  h.nullMeasurable (measurableSet_prefix_live hS)

theorem sigmaFinite_retained_record_ae
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) [SigmaFinite (μ.map f)]
    {R : X → Z} (hR : AEMeasurable R μ) {q : Z → Y} (hq : Measurable q)
    (hretain : q ∘ R = f) (A : Set X) : SigmaFinite ((μ.restrict A).map R) := by
  have hle : (μ.restrict A).map f ≤ μ.map f :=
    Measure.map_mono Measure.restrict_le_self hf
  let : SigmaFinite ((μ.restrict A).map f) := Measure.sigmaFinite_of_le _ hle
  have heq : (((μ.restrict A).map R).map q) = (μ.restrict A).map f := by
    rw [AEMeasurable.map_map_of_aemeasurable hq.aemeasurable hR.restrict, hretain]
  apply SigmaFinite.of_map _ hq.aemeasurable
  rw [heq]
  infer_instance

theorem stoppedArcMarginal_sigmaFinite_ae_of
    (h1 : U6_1b) (h2 : ArcMarginalSigmaFinite) (p : Bool) (B : Window)
    (hB : CoordinateBall B)
    (henum : ArcEnumerator B (arcEnumeration B)) {S : PrefixStop} (hS : S.Valid) :
    SigmaFinite (((arcCampbell p B).restrict {x | arcRemainder x ∈ S.live}).map
      (fun x => arcPrefixRecord x S)) := by
  let := arcMarginal_sigmaFinite_of h2 p B hB
  exact sigmaFinite_retained_record_ae (arcCampbell p B) measurable_snd
    (arcPrefixRecord_aemeasurable (arcRemainder_aemeasurable_of h1 p B henum) hS)
    measurable_fst rfl _

end CriticalFK.P204
