import CriticalFK.P49NormalizationTopology
import CriticalFK.P49CoordinateScale
import CriticalFK.P49ThreeMarks

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P49
open ST2 S01

local instance NormalizationContinuitySphereMetric : MetricSpace Sphere := Lib.CurveBorel.sphMetric
local instance NormalizationContinuitySphereCountable : SecondCountableTopology Sphere :=
  Lib.CurveBorel.sph_secondCountable

abbrev ChargedSample := (ℝ × State) × (Fin 3 → Sphere)
def goodChargedSample : Set ChargedSample := {x | x.1.1 ≠ 0 ∧ DistinctMarks x.2}
def normalizeChargedSample (x : ChargedSample) : State :=
  (recoordinate x.1.1 x.1.2.1 (normalizingMap x.2),
    reembeddedArea (normalizingMap x.2) x.1.2.2)

theorem measurableSet_goodChargedSample : MeasurableSet goodChargedSample :=
  ((measurable_fst.comp measurable_fst) (measurableSet_singleton (0 : ℝ)).compl).inter
    (measurable_snd measurableSet_distinct)

theorem continuousOn_normalizeChargedSample (h : S01.U2_4_Pullback) :
    ContinuousOn normalizeChargedSample goodChargedSample := by
  let : MetricSpace SphereProbability := TopologicalSpace.metrizableSpaceMetric SphereProbability
  apply continuousOn_iff_continuous_restrict.mpr
  apply Continuous.prodMk
  · apply continuous_iff_seqContinuous.mpr
    intro u x ht
    have hq : Tendsto (fun n => (u n).val.1.1) atTop (𝓝 x.val.1.1) :=
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).tendsto x |>.comp ht
    have hH : Tendsto (fun n => (u n).val.1.2.1) atTop (𝓝 x.val.1.2.1) :=
      (continuous_fst.comp (continuous_snd.comp
        (continuous_fst.comp continuous_subtype_val))).tendsto x |>.comp ht
    have hp : Tendsto (fun n => (u n).val.2) atTop (𝓝 x.val.2) :=
      (continuous_snd.comp continuous_subtype_val).tendsto x |>.comp ht
    have hs := h.2.2.2.2.1
    have hc := h.2.2.2.2.2.1 _ _ (fun n => (u n).prop.2) x.prop.2 hp
    let H : ℕ → HMinusOne := fun n => (2 / (u n).val.1.1) • (u n).val.1.2.1
    let K : HMinusOne := (2 / x.val.1.1) • x.val.1.2.1
    have hHK : Tendsto H atTop (𝓝 K) :=
      ((tendsto_const_nhds (x := (2 : ℝ))).div hq x.prop.1).smul hH
    have hr := (h.2.2.1 _ _ (fun n => hs _ (u n).prop.2) (hs _ x.prop.2) hc
      H K hHK).2 (fun _ => 2) tendsto_const_nhds
    have he (p : Fin 3 → Sphere) (hd : DistinctMarks p) (J : HMinusOne) :
        chargedPullback 2 (normalizingMap p) J = recoordinate 2 J (normalizingMap p) :=
      (h.2.1 _ (hs _ hd)).2 2 J (normalizingMap_spec hd).1
    have hr' : Tendsto (fun n => recoordinate 2 (H n) (normalizingMap (u n).val.2))
        atTop (𝓝 (recoordinate 2 K (normalizingMap x.val.2))) := by
      simpa only [he _ x.prop.2, he _ (u _).prop.2] using hr
    have hh := (hq.div_const 2).smul hr'
    convert hh using 1
    · funext n
      exact recoordinate_from_two _ (u n).prop.1 _ _ (normalizingMap_spec (u n).prop.2).1
    · exact congrArg nhds (recoordinate_from_two _ x.prop.1 _ _ (normalizingMap_spec x.prop.2).1)
  · exact continuous_reembeddedArea.comp
      ((continuous_snd.comp (continuous_snd.comp
        (continuous_fst.comp continuous_subtype_val))).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun x => x.prop.2))

theorem normalizeChargedSample_aemeasurable (h : S01.U2_4_Pullback)
    {P : Measure ChargedSample} (hP : ∀ᵐ x ∂P, x ∈ goodChargedSample) :
    AEMeasurable normalizeChargedSample P := by
  have hm := (continuousOn_normalizeChargedSample h).aemeasurable
    (μ := P) measurableSet_goodChargedSample
  rwa [Measure.restrict_eq_self_of_ae_mem hP] at hm

end CriticalFK.P49
