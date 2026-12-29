import CriticalFK.P555Gauge
import CriticalFK.I01StatementsFieldKernels
import CriticalFK.P11MeasurableScalar
import CriticalFK.P342Gauge
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! P555: the two actual germ laws and their affine images are probabilities. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P555
open I01

theorem measurable_sigma_in {I : Type*} {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] (i : I) : Measurable (Sigma.mk i : E i → Σ i, E i) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.1 hs i

theorem measurable_kernel_readout {Ω X Y Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (K : Kernel X Y) [IsMarkovKernel K] {t : Ω → X} (ht : Measurable t)
    {f : Ω × Y → Z} (hf : Measurable f) :
    Measurable (fun ω => (K (t ω)).map (fun w => f (ω, w))) := by
  let L : Kernel Ω Y := ⟨fun ω => K (t ω), K.measurable.comp ht⟩
  letI : IsMarkovKernel L := ⟨fun ω => (inferInstance : IsProbabilityMeasure (K (t ω)))⟩
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have he (ω : Ω) : (K (t ω)).map (fun w => f (ω,w)) A =
      L ω (Prod.mk ω ⁻¹' (f ⁻¹' A)) :=
    Measure.map_apply (hf.comp measurable_prodMk_left) hA
  simp_rw [he]
  exact Kernel.measurable_kernel_prodMk_left (hf hA)

theorem probability_kernel_readout {Ω X Y Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] (K : Kernel X Y) [IsMarkovKernel K]
    {t : Ω → X} (ht : Measurable t) {f : Ω × Y → Z} (hf : Measurable f) :
    IsProbabilityMeasure (P.bind (fun ω => (K (t ω)).map (fun w => f (ω,w)))) := by
  apply isProbabilityMeasure_bind (measurable_kernel_readout K ht hf).aemeasurable
  exact Filter.Eventually.of_forall fun ω =>
    (Measure.isProbabilityMeasure_map_iff (hf.comp measurable_prodMk_left).aemeasurable).2
      inferInstance

instance probability_affineGaugeLaw : IsProbabilityMeasure affineGaugeLaw := by
  unfold affineGaugeLaw
  infer_instance

theorem probability_gaugedLaw {M : Type} [MeasurableSpace M]
    (μ : Measure (GermSample M)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (gaugedLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff (GaugeMeasurable_of M).aemeasurable).2 inferInstance

theorem probability_rawGermLaw (h : I01.FieldCompanionExtension)
    {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (hx : IsRawChartExtraction x) :
    IsProbabilityMeasure (rawGermLaw x) := by
  letI : IsMarkovKernel fieldCompanionKernel := h.1
  letI : IsProbabilityMeasure x.primary.law := hx.1.1.1.2.2.1.1
  have hs : Measurable (fun s : ST2.State => s.1) := continuous_fst.measurable
  have hr : Measurable x.realField := Lib.N25_2.measurable_shiftMap.comp
    (((P11.measurable_localField 2).comp (hs.comp hx.1.2.1.fst.fst.fst)).prodMk hx.1.2.2.1)
  have hc : Measurable (fun ω => fun j => (⟨primaryCoordinate x.primary ω j,
      (primaryCoordinate x.primary ω j).continuous⟩ : I01.SphereMap)) :=
    measurable_pi_iff.2 fun j => (hx.2.1 j).1
  have hf : Measurable (fun ω => fun j => x.primary.finite j ω) :=
    measurable_pi_iff.2 fun j => (hx.1.1.1.2.1 j).2.1
  have hm : Measurable (fun p : Ω × S10.WallSample =>
      ((x.realField p.1,p.2.1), (fun j => (⟨primaryCoordinate x.primary p.1 j,
        (primaryCoordinate x.primary p.1 j).continuous⟩ : I01.SphereMap)),
          fun j => x.primary.finite j p.1)) :=
    ((hr.comp measurable_fst |>.prodMk measurable_snd.fst).prodMk
      ((hc.comp measurable_fst).prodMk (hf.comp measurable_fst)))
  have hh := probability_kernel_readout x.primary.law fieldCompanionKernel hx.1.2.1.fst.fst hm
  exact hh

theorem probability_exactGermLaw (h : I01.FieldCompanionExtension)
    {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ)
    (hx : IsEarlySpatialExtraction x T) : IsProbabilityMeasure (exactGermLaw x) := by
  letI : IsMarkovKernel fieldCompanionKernel := h.1
  letI : IsProbabilityMeasure x.law := hx.1.2.1
  have hs : Measurable (fun s : ST2.State => s.1) := continuous_fst.measurable
  have hr : Measurable (fun ω => ST2.localField 2 (x.limit ω).1.1.1) :=
    (P11.measurable_localField 2).comp (hs.comp hx.1.2.2.2.1.fst.fst)
  have hc : Measurable (fun ω => fun j => (⟨x.coordinate ω j,
      (x.coordinate ω j).continuous⟩ : I01.SphereMap)) :=
    measurable_pi_iff.2 hx.2.2.2.2.2
  have hf : Measurable (fun ω => fun j => (⟨x.index j, x.finite j ω⟩ : Σ k, FiniteSample k)) :=
    measurable_pi_iff.2 fun j => (measurable_sigma_in (x.index j)).comp (hx.1.2.2.1 j).1
  have hm : Measurable (fun p : Ω × S10.WallSample =>
      ((ST2.localField 2 (x.limit p.1).1.1.1,p.2.1), (fun j => (⟨x.coordinate p.1 j,
        (x.coordinate p.1 j).continuous⟩ : I01.SphereMap)),
          fun j => (⟨x.index j, x.finite j p.1⟩ : Σ k, FiniteSample k))) :=
    ((hr.comp measurable_fst |>.prodMk measurable_snd.fst).prodMk
      ((hc.comp measurable_fst).prodMk (hf.comp measurable_fst)))
  have hh := probability_kernel_readout x.law fieldCompanionKernel hx.1.2.2.2.1.fst hm
  exact hh

theorem GermLawsActual_of (h : I01.FieldCompanionExtension) : I01.GermLawsActual := by
  constructor
  · intro Ω _ x hx unit hunit hEL
    letI := probability_rawGermLaw h x hx
    exact ⟨inferInstance, probability_gaugedLaw _⟩
  · intro Ω _ x T hx
    letI := probability_exactGermLaw h x T hx
    exact ⟨inferInstance, probability_gaugedLaw _⟩

end CriticalFK.P555

#print axioms CriticalFK.P555.GaugeMeasurable_of
#print axioms CriticalFK.P555.GermLawsActual_of
