import CriticalFK.S01StatementsLocalLaws
import CriticalFK.P47Measurability
import CriticalFK.P53Selector
import Mathlib.Probability.Kernel.Composition.Prod

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P51
open S01

theorem measurable_iidSamples {X E : Type} [MeasurableSpace X] [MeasurableSpace E]
    {M : X → Measure E} (hM : Measurable M) [∀ x, IsFiniteMeasure (M x)] (k : ℕ) :
    Measurable (fun x => iidSamples k (M x)) := by
  unfold iidSamples
  apply Measurable.measure_of_isPiSystem (generateFrom_pi).symm isPiSystem_pi
  · rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe (hs i (mem_univ i))).comp hM
  · simp only [Measure.pi_univ]
    exact Finset.measurable_prod _ fun _ _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp hM

theorem measurable_sampleKernel {X E : Type} [MeasurableSpace X] [MeasurableSpace E]
    {M : X → Measure E} (hM : Measurable M) (h1 : ∀ x, M x univ ≤ 1) (k : ℕ) :
    Measurable (sampleKernel k M) := by
  letI : ∀ x, IsFiniteMeasure (M x) := fun x => ⟨(h1 x).trans_lt ENNReal.one_lt_top⟩
  let κ : Kernel X (Fin k → E) := ⟨fun x => iidSamples k (M x), measurable_iidSamples hM k⟩
  letI : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun x => by
    change Measure.pi (fun _ : Fin k => M x) univ ≤ 1
    rw [Measure.pi_univ]
    exact Finset.prod_le_one fun i _ => h1 x⟩
  convert ((Kernel.deterministic (id : X → X) measurable_id) ×ₖ κ).measurable using 1
  funext x
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod]
  rfl

theorem normalizedCylinderArea_le_one (ω : ShapeSample) :
    normalizedCylinderArea ω univ ≤ 1 := by
  haveI : IsZeroOrProbabilityMeasure (normalizedCylinderArea ω) := by
    change IsZeroOrProbabilityMeasure
      ((criticalCylinderMeasure ω univ)⁻¹ • criticalCylinderMeasure ω)
    infer_instance
  rcases eq_zero_or_isProbabilityMeasure (normalizedCylinderArea ω) with h | h
  · simp [h]
  · letI := h
    simp

theorem measurable_lateralCritical : Measurable lateralCritical := by
  apply (P53.measurable_criticalChaos deletedPlane).comp
  apply LQGMetric.measurable_distOn_iff.mpr
  intro φ
  change Measurable (fun ω : ShapeSample =>
    lateralField ω φ - regular deletedPlane (fun z => 2 * Real.log ‖z‖) φ)
  exact ((LQGMetric.measurable_distOn_apply φ).comp
    ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_snd.snd)).sub_const _

theorem measurable_normalizedCylinderArea : Measurable normalizedCylinderArea :=
  P47.measurable_normalizedCylinderArea measurable_lateralCritical

theorem measurable_translatedCriticalArea : Measurable translatedCriticalArea := by
  let κ : Kernel (ShapeSample × ℝ) ℂ :=
    ⟨fun x => normalizedCylinderArea x.1, measurable_normalizedCylinderArea.comp measurable_fst⟩
  letI : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top,
    fun x => normalizedCylinderArea_le_one x.1⟩
  let f : (ShapeSample × ℝ) × ℂ → ℂ := fun x => (Real.exp x.1.2 : ℂ) * x.2
  have hf : Measurable f :=
    (Complex.measurable_ofReal.comp measurable_fst.snd.exp).mul measurable_snd
  convert (((Kernel.deterministic (id : ShapeSample × ℝ → ShapeSample × ℝ)
    measurable_id) ×ₖ κ).map f).measurable using 1
  funext x
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.deterministic_apply,
    Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

theorem translatedCriticalArea_le_one (x : ShapeSample × ℝ) :
    translatedCriticalArea x univ ≤ 1 := by
  have hm : Measurable (fun z : ℂ => (Real.exp x.2 : ℂ) * z) := measurable_const.mul measurable_id
  rw [translatedCriticalArea, translateArea, Measure.map_apply hm MeasurableSet.univ,
    preimage_univ]
  exact normalizedCylinderArea_le_one x.1

/-- The global kernel clause of L2.8 holds even at the zero-mass fallback. -/
theorem sampleKernel_measurable (k : ℕ) :
    Measurable (sampleKernel k translatedCriticalArea) :=
  measurable_sampleKernel measurable_translatedCriticalArea translatedCriticalArea_le_one k

#print axioms P53.measurable_criticalChaos
#print axioms P47.measurable_normalizedCylinderArea
#print axioms sampleKernel_measurable

end CriticalFK.P51
