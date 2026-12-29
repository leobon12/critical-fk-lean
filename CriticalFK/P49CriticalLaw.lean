import CriticalFK.P49StateGiry

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P49
open ST2 S01

local instance CriticalLawSphereMetric : MetricSpace Sphere := Lib.CurveBorel.sphMetric
local instance CriticalLawSphereCountable : SecondCountableTopology Sphere :=
  Lib.CurveBorel.sph_secondCountable

def chargedMarkKernel (x : ℝ × State) : Measure ChargedSample :=
  (threeAreaMarks (x.2.2 : Measure Sphere)).map (fun p => (x, p))

theorem measurable_chargedMarkKernel : Measurable chargedMarkKernel := by
  let ν : ℝ × State → ProbabilityMeasure (Fin 3 → Sphere) :=
    fun x => probabilityVersion (iidSamples 3 (x.2.2 : Measure Sphere))
  have hm : Measurable fun x => (ν x : Measure (Fin 3 → Sphere)) := by
    simp only [ν, P48.probabilityVersion_coe]
    exact (P48.measurable_iidSamples 3).comp (continuous_snd.comp continuous_snd).measurable
  have he (x : ℝ × State) : (ν x : Measure (Fin 3 → Sphere)) =
      threeAreaMarks (x.2.2 : Measure Sphere) := by
    simp [ν, P48.probabilityVersion_coe, threeAreaMarks_eq_pi]
  unfold chargedMarkKernel
  simpa only [he] using P48.measurable_append ν hm

theorem chargedMarkKernel_probability (x : ℝ × State) :
    IsProbabilityMeasure (chargedMarkKernel x) := by
  have := threeAreaMarks_probability (x.2.2 : Measure Sphere)
  exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).mpr inferInstance

theorem appendThree_exact (P : ProbabilityMeasure (ℝ × State)) :
    (appendThree P : Measure ChargedSample) = (P : Measure (ℝ × State)).bind chargedMarkKernel := by
  apply probabilityVersion_exact
  exact isProbabilityMeasure_bind measurable_chargedMarkKernel.aemeasurable
    (Eventually.of_forall chargedMarkKernel_probability)

theorem appendThree_map {A : Type} [MeasurableSpace A] (P : Measure A)
    [IsProbabilityMeasure P] (X : A → State) (hX : Measurable X) (q : ℝ) :
    (appendThree (probabilityVersion (P.map (fun a => (q, X a)))) : Measure ChargedSample) =
      P.bind (fun a => chargedMarkKernel (q, X a)) := by
  rw [appendThree_exact, probabilityVersion_exact _
    ((Measure.isProbabilityMeasure_map_iff (measurable_const.prodMk hX).aemeasurable).mpr
      inferInstance), bind_map_measurable P (measurable_const.prodMk hX)
        measurable_chargedMarkKernel]

theorem critical_appendThree_eq (h : S01.E2_5) :
    (appendThree (probabilityVersion
      (shapeLaw.map (fun ω => ((2 : ℝ), criticalCylinderState ω))))) =
      (⟨tripleSampleLaw.map (fun x => ((2, criticalCylinderState x.1), x.2)), by
        have := tripleSampleLaw_probability_of h
        exact (Measure.isProbabilityMeasure_map_iff
          ((measurable_const.prodMk ((measurable_criticalCylinderState h).comp measurable_fst)).prodMk
            measurable_snd).aemeasurable).mpr inferInstance⟩ : ProbabilityMeasure ChargedSample) := by
  apply Subtype.ext
  change (appendThree (probabilityVersion
    (shapeLaw.map (fun ω => ((2 : ℝ), criticalCylinderState ω)))) : Measure ChargedSample) =
      tripleSampleLaw.map (fun x => ((2, criticalCylinderState x.1), x.2))
  rw [appendThree_map _ _ (measurable_criticalCylinderState h)]
  change _ = tripleSampleLaw.map _
  have hY : Measurable (fun x : ShapeSample × (Fin 3 → Sphere) =>
      (((2 : ℝ), criticalCylinderState x.1), x.2)) :=
    (measurable_const.prodMk ((measurable_criticalCylinderState h).comp measurable_fst)).prodMk
      measurable_snd
  rw [tripleSampleLaw, map_bind_measurable _ (tripleSampleKernel_measurable_of h) hY]
  apply Measure.bind_congr_right
  filter_upwards [criticalCylinderState_area_of h] with ω hω
  rw [Measure.map_map hY measurable_prodMk_left]
  unfold chargedMarkKernel
  rw [hω]
  rfl

theorem critical_appendThree_good (h : S01.E2_5) :
    ∀ᵐ x ∂(appendThree (probabilityVersion
      (shapeLaw.map (fun ω => ((2 : ℝ), criticalCylinderState ω)))) : Measure ChargedSample),
      x ∈ goodChargedSample := by
  rw [critical_appendThree_eq h]
  apply (ae_map_iff
    ((measurable_const.prodMk ((measurable_criticalCylinderState h).comp measurable_fst)).prodMk
      measurable_snd).aemeasurable measurableSet_goodChargedSample).mpr
  filter_upwards [tripleSampleLaw_marks_of h] with x hx
  exact ⟨by norm_num, hx.1⟩

theorem critical_normalizedLaw_eq (hE : S01.E2_5) (hP : S01.U2_4_Pullback) :
    (appendThree (probabilityVersion
      (shapeLaw.map (fun ω => ((2 : ℝ), criticalCylinderState ω)))) : Measure ChargedSample).map
        safeNormalize = cylinderLimitLaw := by
  rw [critical_appendThree_eq hE]
  change (tripleSampleLaw.map _).map _ = _
  have hY : Measurable (fun x : ShapeSample × (Fin 3 → Sphere) =>
      (((2 : ℝ), criticalCylinderState x.1), x.2)) :=
    (measurable_const.prodMk ((measurable_criticalCylinderState hE).comp measurable_fst)).prodMk
      measurable_snd
  rw [Measure.map_map (measurable_safeNormalize hP) hY]
  apply Measure.map_congr
  filter_upwards [tripleSampleLaw_marks_of hE] with x hx
  exact safeNormalize_eq ⟨by norm_num, hx.1⟩

theorem unweighted_normalizedLaw_tendsto
    (hE : S01.E2_5) (hS : S01.U2_4_Scalar) (hP : S01.U2_4_Pullback) :
    Tendsto (fun γ => probabilityVersion
      (((appendThree (probabilityVersion
        (shapeLaw.map (fun ω => (QGamma γ, subcriticalCylinderState γ ω))))) :
          Measure ChargedSample).map safeNormalize))
      (𝓝[<] (2 : ℝ)) (𝓝 (probabilityVersion cylinderLimitLaw)) := by
  let := TopologicalSpace.metrizableSpaceMetric SphereProbability
  have hc := probability_map_tendsto_ae (measurable_safeNormalize hP)
    ((critical_appendThree_good hE).mono fun x hx => continuousAt_safeNormalize hP hx)
    (unweighted_sampledLaw_tendsto hS)
  rwa [critical_normalizedLaw_eq hE hP] at hc

end CriticalFK.P49
