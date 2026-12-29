import CriticalFK.P48SamplingBase
import CriticalFK.P48Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory BoundedContinuousFunction
namespace CriticalFK.P48

theorem measurable_append {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (ν : A → ProbabilityMeasure B) (hν : Measurable fun a => (ν a : Measure B)) :
    Measurable (fun a => (ν a : Measure B).map (fun b => (a, b))) := by
  let κ : Kernel A B := ⟨fun a => ν a, hν⟩
  let : IsMarkovKernel κ := ⟨fun a => (ν a).prop⟩
  have hm := ((Kernel.deterministic (id : A → A) measurable_id) ×ₖ κ).measurable
  convert hm using 1
  funext a
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod]
  rfl

theorem append_probability {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (ν : A → ProbabilityMeasure B) (a : A) :
    IsProbabilityMeasure ((ν a : Measure B).map (fun b => (a, b))) :=
  (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2 inferInstance

theorem bind_append_probability {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (ν : A → ProbabilityMeasure B) (hν : Measurable fun a => (ν a : Measure B))
    (P : ProbabilityMeasure A) :
    IsProbabilityMeasure ((P : Measure A).bind
      (fun a => (ν a : Measure B).map (fun b => (a, b)))) := by
  apply isProbabilityMeasure_bind (measurable_append ν hν).aemeasurable
  exact Filter.Eventually.of_forall (append_probability ν)

/-- A compact continuously sampled coordinate can be appended to a weak law. -/
theorem continuous_bind_append {A B : Type} [TopologicalSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] [Inhabited A]
    [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [Inhabited B]
    (ν : A → ProbabilityMeasure B) (hν : Continuous ν) :
    Continuous (fun P : ProbabilityMeasure A =>
      ST2.probabilityVersion ((P : Measure A).bind
        (fun a => (ν a : Measure B).map (fun b => (a, b))))) := by
  let : MeasurableSpace (ProbabilityMeasure B) := borel _
  let : BorelSpace (ProbabilityMeasure B) := ⟨rfl⟩
  have hm : Measurable fun a => (ν a : Measure B) :=
    measurable_probability_coe.comp hν.measurable
  let κ : Kernel A (A × B) := ⟨_, measurable_append ν hm⟩
  let : IsMarkovKernel κ := ⟨append_probability ν⟩
  change Continuous (fun P : ProbabilityMeasure A =>
    ST2.probabilityVersion ((P : Measure A).bind κ))
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  let F : A → ℝ := fun a => ∫ b, f (a, b) ∂(ν a)
  have hF : Continuous F := continuous_integral_compact ν hν f.toContinuousMap
  have hbound (a : A) : ‖F a‖ ≤ ‖f‖ := by
    simpa [F] using
      norm_integral_le_of_norm_le_const (μ := (ν a : Measure B))
        (Filter.Eventually.of_forall fun b => f.norm_coe_le_norm (a, b))
  let G : A →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨F, hF⟩ (2 * ‖f‖)
    (fun a a' => (dist_le_norm_add_norm _ _).trans (by
      change ‖F a‖ + ‖F a'‖ ≤ 2 * ‖f‖
      linarith [hbound a, hbound a']))
  have he (P : ProbabilityMeasure A) :
      ∫ z, f z ∂(ST2.probabilityVersion ((P : Measure A).bind κ)) = ∫ a, G a ∂P := by
    rw [probabilityVersion_coe]
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
    · simp only [Kernel.const_apply]
      apply integral_congr_ae
      filter_upwards [] with a
      exact integral_map measurable_prodMk_left.aemeasurable f.continuous.aestronglyMeasurable
    · exact f.integrable _
  simp_rw [he]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction G

end CriticalFK.P48
