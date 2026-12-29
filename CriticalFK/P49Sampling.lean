import CriticalFK.S01StatementsLimit
import Mathlib.Probability.Kernel.Composition.Prod

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P49
open S01

theorem measurable_pt : Measurable (pt : ℂ → ST2.Sphere) :=
  OnePoint.continuous_coe.measurable

/-- Exactness is checked before using a totalized probability version. -/
theorem probabilityVersion_exact {X : Type} [MeasurableSpace X] [Inhabited X]
    (μ : Measure X) (hμ : IsProbabilityMeasure μ) :
    (ST2.probabilityVersion μ : Measure X) = μ := by
  have hv : ST2.probabilityVersion μ = (⟨μ, hμ⟩ : ProbabilityMeasure X) :=
    dif_pos hμ
  exact congrArg (fun ν : ProbabilityMeasure X => (ν : Measure X)) hv

/-- Normalization is finite even at zero and infinite total mass. -/
theorem normalizedCylinderArea_finite (ω : ShapeSample) :
    IsZeroOrProbabilityMeasure (normalizedCylinderArea ω) := by
  change IsZeroOrProbabilityMeasure
    ((criticalCylinderMeasure ω univ)⁻¹ • criticalCylinderMeasure ω)
  infer_instance

/-- The dependent sampling kernel is Borel on the original shape space. -/
theorem endSampleKernel_measurable_of (h : S01.E2_5) :
    Measurable (fun ω : ShapeSample =>
      ((normalizedCylinderArea ω).map pt).map (fun z => (ω, z))) := by
  let κ : Kernel ShapeSample ℂ := ⟨normalizedCylinderArea, h.2.1⟩
  let : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun ω => by
    have := normalizedCylinderArea_finite ω
    change normalizedCylinderArea ω univ ≤ 1
    rcases eq_zero_or_isProbabilityMeasure (normalizedCylinderArea ω) with he | hp
    · simp [he]
    · let := hp
      simp⟩
  have hm := ((Kernel.deterministic (id : ShapeSample → ShapeSample) measurable_id)
    ×ₖ (κ.map pt)).measurable
  convert hm using 1
  funext ω
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod,
    Kernel.map_apply _ measurable_pt]
  rfl

theorem endSampleLaw_probability_of (h : S01.E2_5) :
    IsProbabilityMeasure endSampleLaw := by
  apply isProbabilityMeasure_bind (endSampleKernel_measurable_of h).aemeasurable
  filter_upwards [h.2.2] with ω hω
  have := hω.2.2.1
  have : IsProbabilityMeasure ((normalizedCylinderArea ω).map pt) :=
    (Measure.isProbabilityMeasure_map_iff measurable_pt.aemeasurable).2 inferInstance
  exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2
    inferInstance

theorem endSampleLaw_avoids_ends_of (h : S01.E2_5) :
    ∀ᵐ x ∂endSampleLaw, x.2 ≠ pt 0 ∧ x.2 ≠ pole := by
  rw [ae_iff]
  have hm : MeasurableSet {x : ShapeSample × ST2.Sphere |
      ¬ (x.2 ≠ pt 0 ∧ x.2 ≠ pole)} := by measurability
  rw [endSampleLaw, Measure.bind_apply hm (endSampleKernel_measurable_of h).aemeasurable]
  apply (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
  filter_upwards [h.2.2] with ω hω
  rw [Measure.map_apply measurable_prodMk_left hm]
  have he : (fun z : ST2.Sphere => (ω, z)) ⁻¹'
      {x : ShapeSample × ST2.Sphere | ¬ (x.2 ≠ pt 0 ∧ x.2 ≠ pole)} =
      ({pt 0} : Set ST2.Sphere) ∪ {pole} := by
    ext z
    simp only [mem_preimage, mem_setOf_eq, mem_union, mem_singleton_iff]
    tauto
  rw [he]
  apply le_antisymm _ zero_le
  exact (measure_union_le _ _).trans (by rw [hω.2.2.2.2.1, hω.2.2.2.2.2, zero_add])

theorem criticalCylinderState_area_of (h : S01.E2_5) :
    ∀ᵐ ω ∂shapeLaw,
      ((criticalCylinderState ω).2 : Measure ST2.Sphere) =
        (normalizedCylinderArea ω).map pt := by
  filter_upwards [h.2.2] with ω hω
  have := hω.2.2.1
  apply probabilityVersion_exact
  exact (Measure.isProbabilityMeasure_map_iff measurable_pt.aemeasurable).2 inferInstance

/-- Pushforward areas need no almost-sure qualification: a homeomorphism preserves
probability, so the fallback in `reembeddedArea` never occurs. -/
theorem reembeddedArea_exact (f : ST2.Sphere ≃ₜ ST2.Sphere)
    (μ : ST2.SphereProbability) :
    (ST2.reembeddedArea f μ : Measure ST2.Sphere) =
      (μ : Measure ST2.Sphere).map f.symm := by
  apply probabilityVersion_exact
  exact (Measure.isProbabilityMeasure_map_iff f.symm.continuous.measurable.aemeasurable).2
    inferInstance

theorem resampledState_area (s : ST2.State) (p : Fin 3 → ST2.Sphere) :
    ((ST2.resampledState s p).2 : Measure ST2.Sphere) =
      (s.2 : Measure ST2.Sphere).map (ST2.normalizingMap p).symm :=
  reembeddedArea_exact _ _

/-- The area coordinate rule in resampling holds for every input law. -/
theorem resampling_area_rule (P : ST2.Law) :
    ∀ᵐ sp ∂ST2.stateAndMarks P,
      ((ST2.resampledState sp.1 sp.2).2 : Measure ST2.Sphere) =
        (sp.1.2 : Measure ST2.Sphere).map (ST2.normalizingMap sp.2).symm :=
  Filter.Eventually.of_forall fun sp => resampledState_area sp.1 sp.2

end CriticalFK.P49
