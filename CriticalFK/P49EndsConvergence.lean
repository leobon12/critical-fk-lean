import CriticalFK.P49MarkedConvergence
import CriticalFK.P49EndsTransport

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P49
open ST2 S01

local instance EndsConvergenceSphereMetric : MetricSpace Sphere := Lib.CurveBorel.sphMetric
local instance EndsConvergenceSphereCountable : SecondCountableTopology Sphere :=
  Lib.CurveBorel.sph_secondCountable

def oneMarkProbability (x : ℝ × State) : ProbabilityMeasure Sphere := x.2.2

theorem continuous_oneMarkProbability : Continuous oneMarkProbability :=
  continuous_snd.comp continuous_snd

def normalizeEnds (x : (ℝ × State) × Sphere) : State :=
  safeNormalize (x.1, S33.endMarks x.2)

theorem measurable_normalizeEnds (hP : S01.U2_4_Pullback) : Measurable normalizeEnds :=
  (measurable_safeNormalize hP).comp
    (measurable_fst.prodMk (continuous_endMarks.measurable.comp measurable_snd))

theorem continuousAt_normalizeEnds (hP : S01.U2_4_Pullback)
    {x : (ℝ × State) × Sphere} (hq : x.1.1 ≠ 0)
    (hx : x.2 ≠ pt 0) (hi : x.2 ≠ pole) : ContinuousAt normalizeEnds x :=
  (continuousAt_safeNormalize hP ⟨hq, endMarks_distinct hx hi⟩).comp
    (continuous_fst.prodMk (continuous_endMarks.comp continuous_snd)).continuousAt

def endNormalizeKernel (q : ℝ) (s : State) : Measure State :=
  markingKernel oneMarkProbability normalizeEnds (q, s)

theorem measurable_endNormalizeKernel (hP : S01.U2_4_Pullback) (q : ℝ) :
    Measurable (endNormalizeKernel q) :=
  (measurable_markingKernel continuous_oneMarkProbability (measurable_normalizeEnds hP)).comp
    (measurable_const.prodMk measurable_id)

theorem endNormalizeKernel_probability (hP : S01.U2_4_Pullback) (q : ℝ) (s : State) :
    IsProbabilityMeasure (endNormalizeKernel q s) :=
  markingKernel_probability _ (measurable_normalizeEnds hP) _

theorem endNormalizeKernel_eq (q : ℝ) (s : State) : endNormalizeKernel q s =
    (s.2 : Measure Sphere).map (fun x => safeNormalize ((q, s), S33.endMarks x)) := rfl

def endShapeKernel (γ : ℝ) (ω : ShapeSample) : Measure State :=
  endNormalizeKernel (QGamma γ) (subcriticalCylinderState γ ω)

theorem measurable_endShapeKernel (hP : S01.U2_4_Pullback) (γ : ℝ) :
    Measurable (endShapeKernel γ) :=
  (measurable_endNormalizeKernel hP _).comp (measurable_subcriticalCylinderState γ)

theorem critical_appended_one (hE : S01.E2_5) :
    shapeLaw.bind (fun ω => appendedKernel oneMarkProbability (2, criticalCylinderState ω)) =
      endSampleLaw.map (fun x => (((2 : ℝ), criticalCylinderState x.1), x.2)) := by
  have hY : Measurable (fun x : ShapeSample × Sphere =>
      (((2 : ℝ), criticalCylinderState x.1), x.2)) :=
    (measurable_const.prodMk ((measurable_criticalCylinderState hE).comp measurable_fst)).prodMk
      measurable_snd
  rw [endSampleLaw, map_bind_measurable _ (endSampleKernel_measurable_of hE) hY]
  apply Measure.bind_congr_right
  filter_upwards [criticalCylinderState_area_of hE] with ω hω
  rw [Measure.map_map hY measurable_prodMk_left]
  change ((criticalCylinderState ω).2 : Measure Sphere).map _ = _
  rw [hω]
  rfl

theorem endMarkedState_aemeasurable_of (hE : S01.E2_5) (hP : S01.U2_4_Pullback) :
    AEMeasurable endMarkedState endSampleLaw := by
  have hm : Measurable (fun x : ShapeSample × Sphere =>
      normalizeEnds ((2, criticalCylinderState x.1), x.2)) :=
    (measurable_normalizeEnds hP).comp
      ((measurable_const.prodMk ((measurable_criticalCylinderState hE).comp measurable_fst)).prodMk
        measurable_snd)
  apply hm.aemeasurable.congr
  filter_upwards [endSampleLaw_avoids_ends_of hE] with x hx
  exact safeNormalize_eq ⟨by norm_num, endMarks_distinct hx.1 hx.2⟩

theorem critical_endKernel_law (hE : S01.E2_5) (hP : S01.U2_4_Pullback) :
    shapeLaw.bind (fun ω => endNormalizeKernel 2 (criticalCylinderState ω)) =
      endSampleLaw.map endMarkedState := by
  have hX : Measurable (fun ω => ((2 : ℝ), criticalCylinderState ω)) :=
    measurable_const.prodMk (measurable_criticalCylinderState hE)
  have hm : Measurable (fun ω => appendedKernel oneMarkProbability (2, criticalCylinderState ω)) :=
    (measurable_appendedKernel continuous_oneMarkProbability).comp hX
  have hY : Measurable (fun x : ShapeSample × Sphere =>
      (((2 : ℝ), criticalCylinderState x.1), x.2)) :=
    (measurable_const.prodMk ((measurable_criticalCylinderState hE).comp measurable_fst)).prodMk
      measurable_snd
  simp only [endNormalizeKernel, markingKernel_eq (measurable_normalizeEnds hP)]
  rw [← map_bind_measurable _ hm (measurable_normalizeEnds hP), critical_appended_one hE,
    Measure.map_map (measurable_normalizeEnds hP) hY]
  apply Measure.map_congr
  filter_upwards [endSampleLaw_avoids_ends_of hE] with x hx
  exact safeNormalize_eq ⟨by norm_num, endMarks_distinct hx.1 hx.2⟩

theorem unweighted_endLaw_tendsto (hE : S01.E2_5) (hS : S01.U2_4_Scalar)
    (hP : S01.U2_4_Pullback) :
    Tendsto (fun γ => probabilityVersion (shapeLaw.bind (endShapeKernel γ)))
      (𝓝[<] (2 : ℝ)) (𝓝 (probabilityVersion (endSampleLaw.map endMarkedState))) := by
  have hg : ∀ᵐ x ∂shapeLaw.bind
      (fun ω => appendedKernel oneMarkProbability (2, criticalCylinderState ω)),
      x.1.1 ≠ 0 ∧ x.2 ≠ pt 0 ∧ x.2 ≠ pole := by
    rw [critical_appended_one hE]
    apply (ae_map_iff
      ((measurable_const.prodMk ((measurable_criticalCylinderState hE).comp measurable_fst)).prodMk
        measurable_snd).aemeasurable (by measurability)).mpr
    filter_upwards [endSampleLaw_avoids_ends_of hE] with x hx
    exact ⟨by norm_num, hx⟩
  have ht := unweighted_marking_tendsto hE hS continuous_oneMarkProbability
    (measurable_normalizeEnds hP)
    (hg.mono fun x hx => continuousAt_normalizeEnds hP hx.1 hx.2.1 hx.2.2)
  change Tendsto (fun γ => probabilityVersion (shapeLaw.bind (endShapeKernel γ))) _
    (𝓝 (probabilityVersion (shapeLaw.bind
      (fun ω => endNormalizeKernel 2 (criticalCylinderState ω))))) at ht
  rwa [critical_endKernel_law hE hP] at ht

theorem tilted_endLaw_tendsto (h23 : S01.L2_3) (h25 : S01.L2_5)
    (hE : S01.E2_5) (hS : S01.U2_4_Scalar) (hP : S01.U2_4_Pullback) :
    Tendsto (fun γ => probabilityVersion ((tiltedShapeLaw γ).bind (endShapeKernel γ)))
      (𝓝[<] (2 : ℝ)) (𝓝 (probabilityVersion (endSampleLaw.map endMarkedState))) :=
  tilted_kernel_tendsto h23 h25 (measurable_endShapeKernel hP)
    (fun γ ω => endNormalizeKernel_probability hP _ _)
    (unweighted_endLaw_tendsto hE hS hP)

end CriticalFK.P49
