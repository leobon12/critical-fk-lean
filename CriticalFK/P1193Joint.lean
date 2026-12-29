import CriticalFK.P564Topology
import CriticalFK.P564Cylinder
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! P1193: finite products of weakly convergent laws, with a convergent parameter. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P1193
open P564

theorem joint {X Y Z ι : Type*} [TopologicalSpace X] [MeasurableSpace X] (hX : Good X) [TopologicalSpace Y]
    [MeasurableSpace Y] (hY : Good Y) [Fintype ι] {l : Filter Z} {x : Z → X} {x0 : X} (hx : Tendsto x l (𝓝 x0))
    {μ : Z → ι → Measure Y} {ν : ι → Measure Y} (hμ : ∀ z i, IsProbabilityMeasure (μ z i))
    (hν : ∀ i, IsProbabilityMeasure (ν i))
    (h : ∀ i, ∀ g : Y →ᵇ ℝ, Tendsto (fun z => ∫ t, g t ∂μ z i) l (𝓝 (∫ t, g t ∂ν i)))
    (f : (X × (ι → Y)) →ᵇ ℝ) :
    Tendsto (fun z => ∫ t, f (x z, t) ∂Measure.pi (μ z)) l (𝓝 (∫ t, f (x0, t) ∂Measure.pi ν)) := by
  obtain ⟨_, _, _⟩ := hX
  obtain ⟨_, _, _⟩ := hY
  let M : Z → ι → ProbabilityMeasure Y := fun z i => ⟨μ z i, hμ z i⟩
  let N : ι → ProbabilityMeasure Y := fun i => ⟨ν i, hν i⟩
  have h1 : Tendsto M l (𝓝 N) := tendsto_pi_nhds.2 fun i =>
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 (h i)
  have h2 : Tendsto (fun z => ProbabilityMeasure.pi (M z)) l (𝓝 (ProbabilityMeasure.pi N)) :=
    (ProbabilityMeasure.continuous_pi.tendsto N).comp h1
  have h3 : Tendsto (fun z => diracProba (x z)) l (𝓝 (diracProba x0)) := (continuous_diracProba.tendsto x0).comp hx
  have h4 : Tendsto (fun z => (diracProba (x z)).prod (ProbabilityMeasure.pi (M z))) l
      (𝓝 ((diracProba x0).prod (ProbabilityMeasure.pi N))) :=
    (ProbabilityMeasure.continuous_prod.tendsto (diracProba x0, ProbabilityMeasure.pi N)).comp (h3.prodMk_nhds h2)
  have h5 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h4 f
  have e : ∀ (a : X) (L : ι → ProbabilityMeasure Y),
      ∫ w, f w ∂((diracProba a).prod (ProbabilityMeasure.pi L) : Measure (X × (ι → Y))) =
        ∫ t, f (a, t) ∂Measure.pi fun i => (L i : Measure Y) := fun a L => by
    change ∫ w, f w ∂(Measure.dirac a).prod (Measure.pi fun i => (L i : Measure Y)) = _
    rw [Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  simp only [e] at h5
  exact h5

end CriticalFK.P1193
