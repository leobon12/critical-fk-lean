import CriticalFK.P49TiltBound
import CriticalFK.P49AreaConvergence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P49
open ST2 S01

def normalizeKernel (q : ℝ) (s : State) : Measure State :=
  (chargedMarkKernel (q, s)).map safeNormalize

theorem measurable_normalizeKernel (hP : S01.U2_4_Pullback) (q : ℝ) :
    Measurable (normalizeKernel q) :=
  (Measure.measurable_map _ (measurable_safeNormalize hP)).comp
    (measurable_chargedMarkKernel.comp (measurable_const.prodMk measurable_id))

theorem normalizeKernel_probability (hP : S01.U2_4_Pullback) (q : ℝ) (s : State) :
    IsProbabilityMeasure (normalizeKernel q s) := by
  have := chargedMarkKernel_probability (q, s)
  exact (Measure.isProbabilityMeasure_map_iff (measurable_safeNormalize hP).aemeasurable).mpr
    inferInstance

theorem normalizeKernel_eq (hP : S01.U2_4_Pullback) (q : ℝ) (s : State) :
    normalizeKernel q s = (threeAreaMarks (s.2 : Measure Sphere)).map
      (fun p => safeNormalize ((q, s), p)) := by
  rw [normalizeKernel, chargedMarkKernel,
    Measure.map_map (measurable_safeNormalize hP) measurable_prodMk_left]
  rfl

def normalizedShapeKernel (γ : ℝ) (ω : ShapeSample) : Measure State :=
  normalizeKernel (QGamma γ) (subcriticalCylinderState γ ω)

theorem measurable_normalizedShapeKernel (hP : S01.U2_4_Pullback) (γ : ℝ) :
    Measurable (normalizedShapeKernel γ) :=
  (measurable_normalizeKernel hP _).comp (measurable_subcriticalCylinderState γ)

theorem normalizedShapeKernel_probability (hP : S01.U2_4_Pullback) (γ : ℝ) (ω : ShapeSample) :
    IsProbabilityMeasure (normalizedShapeKernel γ ω) := normalizeKernel_probability hP _ _

theorem unweighted_normalizedLaw_bind (hP : S01.U2_4_Pullback) (γ : ℝ) :
    (((appendThree (probabilityVersion
      (shapeLaw.map (fun ω => (QGamma γ, subcriticalCylinderState γ ω))))) :
        Measure ChargedSample).map safeNormalize) = shapeLaw.bind (normalizedShapeKernel γ) := by
  rw [appendThree_map _ _ (measurable_subcriticalCylinderState γ)]
  exact map_bind_measurable _
    (measurable_chargedMarkKernel.comp
      (measurable_const.prodMk (measurable_subcriticalCylinderState γ)))
    (measurable_safeNormalize hP)

theorem measurable_tiltDensity (γ : ℝ) : Measurable (tiltDensity γ) :=
  ((measurable_L_gamma γ).pow_const (tiltPower γ)).div_const _

theorem tilted_normalizedLaw_tendsto
    (h23 : S01.L2_3) (h25 : S01.L2_5) (hE : S01.E2_5)
    (hS : S01.U2_4_Scalar) (hP : S01.U2_4_Pullback) :
    Tendsto (fun γ => probabilityVersion ((tiltedShapeLaw γ).bind (normalizedShapeKernel γ)))
      (𝓝[<] (2 : ℝ)) (𝓝 (probabilityVersion cylinderLimitLaw)) := by
  have hu := unweighted_normalizedLaw_tendsto hE hS hP
  simp only [unweighted_normalizedLaw_bind hP] at hu
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hu ⊢
  intro f
  have hbound : ∀ᶠ γ in 𝓝[<] (2 : ℝ),
      |(∫ s, f s ∂(probabilityVersion ((tiltedShapeLaw γ).bind (normalizedShapeKernel γ)))) -
        ∫ s, f s ∂(probabilityVersion (shapeLaw.bind (normalizedShapeKernel γ)))| ≤
        ‖f‖ * ∫ ω, |(tiltDensity γ ω).toReal - 1| ∂shapeLaw := by
    filter_upwards [NearTwo.eventually h23] with γ hγ
    let : IsProbabilityMeasure (tiltedShapeLaw γ) := hγ.1
    let : IsProbabilityMeasure (shapeLaw.withDensity (tiltDensity γ)) := hγ.1
    have hp := normalizedShapeKernel_probability hP γ
    have hK := measurable_normalizedShapeKernel hP γ
    rw [probabilityVersion_exact _ (isProbabilityMeasure_bind hK.aemeasurable
        (Eventually.of_forall hp)), probabilityVersion_exact _
        (isProbabilityMeasure_bind hK.aemeasurable (Eventually.of_forall hp))]
    exact integral_bind_density_bound shapeLaw (measurable_tiltDensity γ) hK hp f
  have hz : Tendsto (fun γ => ‖f‖ * ∫ ω, |(tiltDensity γ ω).toReal - 1| ∂shapeLaw)
      (𝓝[<] (2 : ℝ)) (𝓝 0) := by
    simpa using h25.2.2.2.2.2.2.2.2.1.const_mul ‖f‖
  have hd := squeeze_zero' (Eventually.of_forall fun γ => abs_nonneg
    ((∫ s, f s ∂(probabilityVersion ((tiltedShapeLaw γ).bind (normalizedShapeKernel γ)))) -
      ∫ s, f s ∂(probabilityVersion (shapeLaw.bind (normalizedShapeKernel γ))))) hbound hz
  have hd' : Tendsto (fun γ =>
      (∫ s, f s ∂(probabilityVersion ((tiltedShapeLaw γ).bind (normalizedShapeKernel γ)))) -
        ∫ s, f s ∂(probabilityVersion (shapeLaw.bind (normalizedShapeKernel γ))))
      (𝓝[<] (2 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hd)
  have hh := hd'.add (hu f)
  simpa only [sub_add_cancel, zero_add] using hh

end CriticalFK.P49
