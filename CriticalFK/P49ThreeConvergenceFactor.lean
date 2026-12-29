import CriticalFK.P49MarkedConvergence
import CriticalFK.P49Limit

/-! The three-sample proof through the same generic lemmas as the ends proof.
This new file factors the argument without changing the checked P49 files. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P49
open ST2 S01

local instance ThreeFactorSphereMetric : MetricSpace Sphere := Lib.CurveBorel.sphMetric
local instance ThreeFactorSphereCountable : SecondCountableTopology Sphere :=
  Lib.CurveBorel.sph_secondCountable

def threeMarkProbability (x : ℝ × State) : ProbabilityMeasure (Fin 3 → Sphere) :=
  probabilityVersion (threeAreaMarks (x.2.2 : Measure Sphere))

theorem continuous_threeMarkProbability : Continuous threeMarkProbability := by
  unfold threeMarkProbability
  simp only [threeAreaMarks_eq_pi]
  exact (P48.continuous_iidSamples 3).comp (continuous_snd.comp continuous_snd)

theorem threeMarkProbability_coe (x : ℝ × State) :
    (threeMarkProbability x : Measure (Fin 3 → Sphere)) =
      threeAreaMarks (x.2.2 : Measure Sphere) :=
  probabilityVersion_exact _ (threeAreaMarks_probability _)

theorem appendedKernel_three (x : ℝ × State) :
    appendedKernel threeMarkProbability x = chargedMarkKernel x := by
  unfold appendedKernel chargedMarkKernel
  rw [threeMarkProbability_coe]

theorem markingKernel_three (hP : S01.U2_4_Pullback) (x : ℝ × State) :
    markingKernel threeMarkProbability safeNormalize x = normalizeKernel x.1 x.2 := by
  rw [markingKernel_eq (measurable_safeNormalize hP), appendedKernel_three]
  rfl

theorem unweighted_threeLaw_tendsto_factored (hE : S01.E2_5)
    (hS : S01.U2_4_Scalar) (hP : S01.U2_4_Pullback) :
    Tendsto (fun γ => probabilityVersion (shapeLaw.bind (normalizedShapeKernel γ)))
      (𝓝[<] (2 : ℝ)) (𝓝 (probabilityVersion cylinderLimitLaw)) := by
  have hg := critical_appendThree_good hE
  rw [appendThree_map _ _ (measurable_criticalCylinderState hE)] at hg
  have hc : ∀ᵐ x ∂shapeLaw.bind
      (fun ω => appendedKernel threeMarkProbability (2, criticalCylinderState ω)),
      ContinuousAt safeNormalize x := by
    simp only [appendedKernel_three]
    exact hg.mono fun x hx => continuousAt_safeNormalize hP hx
  have ht := unweighted_marking_tendsto hE hS continuous_threeMarkProbability
    (measurable_safeNormalize hP) hc
  simp only [markingKernel_three hP] at ht
  have he := critical_normalizedLaw_eq hE hP
  have hm : Measurable (fun ω => chargedMarkKernel ((2 : ℝ), criticalCylinderState ω)) :=
    measurable_chargedMarkKernel.comp
      (measurable_const.prodMk (measurable_criticalCylinderState hE))
  rw [appendThree_map _ _ (measurable_criticalCylinderState hE),
    map_bind_measurable _ hm (measurable_safeNormalize hP)] at he
  change shapeLaw.bind (fun ω => normalizeKernel 2 (criticalCylinderState ω)) =
    cylinderLimitLaw at he
  rwa [he] at ht

theorem tilted_threeLaw_tendsto_factored (h23 : S01.L2_3) (h25 : S01.L2_5)
    (hE : S01.E2_5) (hS : S01.U2_4_Scalar) (hP : S01.U2_4_Pullback) :
    Tendsto (fun γ => probabilityVersion ((tiltedShapeLaw γ).bind (normalizedShapeKernel γ)))
      (𝓝[<] (2 : ℝ)) (𝓝 (probabilityVersion cylinderLimitLaw)) :=
  tilted_kernel_tendsto h23 h25 (measurable_normalizedShapeKernel hP)
    (normalizedShapeKernel_probability hP) (unweighted_threeLaw_tendsto_factored hE hS hP)

theorem P2_6_factored_of (h : CriticalFK.ST2.SubcriticalSetupAll)
    (h23 : CriticalFK.S01.L2_3) (h25 : CriticalFK.S01.L2_5)
    (hE : CriticalFK.S01.E2_5) (hS : CriticalFK.S01.U2_4_Scalar)
    (hP : CriticalFK.S01.U2_4_Pullback) : CriticalFK.S01.P2_6 := by
  have hc : ConvergesInLaw subcriticalLaw (probabilityVersion cylinderLimitLaw) := by
    apply (tilted_threeLaw_tendsto_factored h23 h25 hE hS hP).congr'
    filter_upwards [subcriticalLaw_tilted_eventually h h23 hS hP] with γ hγ
    apply Subtype.ext
    change _ = (subcriticalLaw γ : Measure State)
    rw [← hγ]
    exact probabilityVersion_exact (subcriticalLaw γ : Measure State) inferInstance
  have he := limit_eq_Pcrit hc
  refine ⟨h, tripleSampleLaw_probability_of hE, tripleMarkedState_aemeasurable_of hE,
    tripleSampleLaw_marks_of hE,
    cylinderLimitLaw_eq_Pcrit (cylinderLimitLaw_probability_of hE) hc,
    ?_, fun _ hL => limit_eq_Pcrit hL, ?_⟩
  · exact he ▸ hc
  · exact he ▸ cylinderLimitLaw_resamplingInvariant hE hP

end CriticalFK.P49
