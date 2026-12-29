import CriticalFK.P49TiltedLaw

/-! Common sampling, normalization, and tilt argument for one or three marks.
The previously checked files are unchanged; both specializations below use
these lemmas. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical BoundedContinuousFunction
namespace CriticalFK.P49
open ST2 S01

section Marking
variable {B : Type} [MetricSpace B] [CompactSpace B] [MeasurableSpace B]
  [BorelSpace B] [Inhabited B]

def appendedKernel (ν : ℝ × State → ProbabilityMeasure B) (x : ℝ × State) :
    Measure ((ℝ × State) × B) := (ν x : Measure B).map (fun b => (x, b))

def markingKernel (ν : ℝ × State → ProbabilityMeasure B)
    (f : (ℝ × State) × B → State) (x : ℝ × State) : Measure State :=
  (ν x : Measure B).map (fun b => f (x, b))

theorem measurable_appendedKernel {ν : ℝ × State → ProbabilityMeasure B}
    (hν : Continuous ν) : Measurable (appendedKernel ν) := by
  let : MeasurableSpace (ProbabilityMeasure B) := borel _
  let : BorelSpace (ProbabilityMeasure B) := ⟨rfl⟩
  exact P48.measurable_append ν (P48.measurable_probability_coe.comp hν.measurable)

theorem markingKernel_eq {ν : ℝ × State → ProbabilityMeasure B}
    {f : (ℝ × State) × B → State} (hf : Measurable f) (x : ℝ × State) :
    markingKernel ν f x = (appendedKernel ν x).map f := by
  rw [appendedKernel, Measure.map_map hf measurable_prodMk_left]
  rfl

theorem measurable_markingKernel {ν : ℝ × State → ProbabilityMeasure B}
    (hν : Continuous ν) {f : (ℝ × State) × B → State} (hf : Measurable f) :
    Measurable (markingKernel ν f) := by
  rw [show markingKernel ν f = (fun x => (appendedKernel ν x).map f) from
    funext (markingKernel_eq hf)]
  exact (Measure.measurable_map f hf).comp (measurable_appendedKernel hν)

theorem markingKernel_probability (ν : ℝ × State → ProbabilityMeasure B)
    {f : (ℝ × State) × B → State} (hf : Measurable f) (x : ℝ × State) :
    IsProbabilityMeasure (markingKernel ν f x) :=
  (Measure.isProbabilityMeasure_map_iff
    (hf.comp measurable_prodMk_left).aemeasurable).mpr inferInstance

theorem appendedLaw_map {A : Type} [MeasurableSpace A] (P : Measure A)
    [IsProbabilityMeasure P] {X : A → ℝ × State} (hX : Measurable X)
    {ν : ℝ × State → ProbabilityMeasure B} (hν : Continuous ν) :
    (probabilityVersion ((probabilityVersion (P.map X) : Measure (ℝ × State)).bind
      (appendedKernel ν)) : Measure ((ℝ × State) × B)) =
        P.bind (fun a => appendedKernel ν (X a)) := by
  rw [probabilityVersion_exact _ (isProbabilityMeasure_bind
    (measurable_appendedKernel hν).aemeasurable
    (Eventually.of_forall (P48.append_probability ν))),
    probabilityVersion_exact _ ((Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr
      inferInstance), bind_map_measurable P hX (measurable_appendedKernel hν)]

theorem unweighted_marking_tendsto (hE : S01.E2_5) (hS : S01.U2_4_Scalar)
    {ν : ℝ × State → ProbabilityMeasure B} (hν : Continuous ν)
    {f : (ℝ × State) × B → State} (hf : Measurable f)
    (hc : ∀ᵐ x ∂shapeLaw.bind (fun ω => appendedKernel ν (2, criticalCylinderState ω)),
      ContinuousAt f x) :
    Tendsto (fun γ => probabilityVersion (shapeLaw.bind
      (fun ω => markingKernel ν f (QGamma γ, subcriticalCylinderState γ ω))))
      (𝓝[<] (2 : ℝ)) (𝓝 (probabilityVersion (shapeLaw.bind
        (fun ω => markingKernel ν f (2, criticalCylinderState ω))))) := by
  let := Lib.CurveBorel.sphMetric
  let := Lib.CurveBorel.sph_secondCountable
  let := TopologicalSpace.metrizableSpaceMetric SphereProbability
  have ht := (P48.continuous_bind_append ν hν).continuousAt.tendsto.comp
    (charged_stateLaw_tendsto hS)
  have hc' : ∀ᵐ x ∂(probabilityVersion
      ((probabilityVersion (shapeLaw.map (fun ω => ((2 : ℝ), criticalCylinderState ω))) :
        Measure (ℝ × State)).bind (appendedKernel ν)) : Measure ((ℝ × State) × B)),
      ContinuousAt f x := by
    rwa [appendedLaw_map shapeLaw
      (measurable_const.prodMk (measurable_criticalCylinderState hE)) hν]
  have hh := probability_map_tendsto_ae hf hc' ht
  have he {X : ShapeSample → ℝ × State} (hX : Measurable X) :
      (probabilityVersion ((probabilityVersion (shapeLaw.map X) : Measure (ℝ × State)).bind
        (appendedKernel ν)) : Measure ((ℝ × State) × B)).map f =
          shapeLaw.bind (fun ω => markingKernel ν f (X ω)) := by
    have hm : Measurable (fun a => appendedKernel ν (X a)) :=
      (measurable_appendedKernel hν).comp hX
    rw [appendedLaw_map shapeLaw hX hν, map_bind_measurable _ hm hf]
    simp only [markingKernel_eq hf]
  change Tendsto (fun γ => probabilityVersion
    ((probabilityVersion ((probabilityVersion (shapeLaw.map
      (fun ω => (QGamma γ, subcriticalCylinderState γ ω))) : Measure (ℝ × State)).bind
        (appendedKernel ν)) : Measure ((ℝ × State) × B)).map f)) _ _ at hh
  simpa only [he (measurable_const.prodMk (measurable_criticalCylinderState hE)),
    he (measurable_const.prodMk (measurable_subcriticalCylinderState _))] using hh

end Marking

/-- An L1 perturbation of the source law does not change a limit under any
measurable probability kernel, including kernels depending on the parameter. -/
theorem tilted_kernel_tendsto (h23 : S01.L2_3) (h25 : S01.L2_5)
    {K : ℝ → ShapeSample → Measure State} (hK : ∀ γ, Measurable (K γ))
    (hp : ∀ γ ω, IsProbabilityMeasure (K γ ω)) {L : Law}
    (hu : Tendsto (fun γ => probabilityVersion (shapeLaw.bind (K γ)))
      (𝓝[<] (2 : ℝ)) (𝓝 L)) :
    Tendsto (fun γ => probabilityVersion ((tiltedShapeLaw γ).bind (K γ)))
      (𝓝[<] (2 : ℝ)) (𝓝 L) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hu ⊢
  intro f
  have hbound : ∀ᶠ γ in 𝓝[<] (2 : ℝ),
      |(∫ s, f s ∂(probabilityVersion ((tiltedShapeLaw γ).bind (K γ)))) -
        ∫ s, f s ∂(probabilityVersion (shapeLaw.bind (K γ)))| ≤
        ‖f‖ * ∫ ω, |(tiltDensity γ ω).toReal - 1| ∂shapeLaw := by
    filter_upwards [NearTwo.eventually h23] with γ hγ
    let : IsProbabilityMeasure (tiltedShapeLaw γ) := hγ.1
    let : IsProbabilityMeasure (shapeLaw.withDensity (tiltDensity γ)) := hγ.1
    rw [probabilityVersion_exact _ (isProbabilityMeasure_bind (hK γ).aemeasurable
        (Eventually.of_forall (hp γ))), probabilityVersion_exact _
        (isProbabilityMeasure_bind (hK γ).aemeasurable (Eventually.of_forall (hp γ)))]
    exact integral_bind_density_bound shapeLaw (measurable_tiltDensity γ) (hK γ) (hp γ) f
  have hz : Tendsto (fun γ => ‖f‖ * ∫ ω, |(tiltDensity γ ω).toReal - 1| ∂shapeLaw)
      (𝓝[<] (2 : ℝ)) (𝓝 0) := by
    simpa using h25.2.2.2.2.2.2.2.2.1.const_mul ‖f‖
  have hd := squeeze_zero' (Eventually.of_forall fun γ => abs_nonneg
    ((∫ s, f s ∂(probabilityVersion ((tiltedShapeLaw γ).bind (K γ)))) -
      ∫ s, f s ∂(probabilityVersion (shapeLaw.bind (K γ))))) hbound hz
  have hd' : Tendsto (fun γ =>
      (∫ s, f s ∂(probabilityVersion ((tiltedShapeLaw γ).bind (K γ)))) -
        ∫ s, f s ∂(probabilityVersion (shapeLaw.bind (K γ))))
      (𝓝[<] (2 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hd)
  simpa only [sub_add_cancel, zero_add] using hd'.add (hu f)

end CriticalFK.P49
