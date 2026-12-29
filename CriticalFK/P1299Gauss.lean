import CriticalFK.P1299Shift
import CriticalFK.P1299Products

/-! The limit law: independent standard Gaussian variables are added to a finite law ν and
scaled by the coordinates of ν. Tests of product form determine it. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal
namespace CriticalFK.P1299

variable {ι : Type} [Fintype ι]

/-- Independent standard Gaussian variables. -/
def gauss (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  volume.withDensity fun ξ => ENNReal.ofReal ((stdMass ι)⁻¹ * std ξ)

theorem std_measurable : Measurable (std (ι := ι)) := by
  have : Continuous (std (ι := ι)) := by unfold std; fun_prop
  exact this.measurable

theorem gauss_integral (f : (ι → ℝ) → ℝ) :
    ∫ ξ, f ξ ∂gauss ι = (stdMass ι)⁻¹ * ∫ ξ, f ξ * std ξ := by
  have hm : Measurable fun ξ : ι → ℝ => ENNReal.ofReal ((stdMass ι)⁻¹ * std ξ) :=
    (std_measurable.const_mul _).ennreal_ofReal
  unfold gauss
  rw [integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 (stdMass_pos (ι := ι)).le) (std_pos ξ).le)]
  ring

instance gauss_probability : IsProbabilityMeasure (gauss ι) := by
  constructor
  unfold gauss
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((std_integrable (ι := ι)).const_mul _)
      (.of_forall fun ξ => mul_nonneg (inv_nonneg.2 (stdMass_pos (ι := ι)).le) (std_pos ξ).le),
    integral_const_mul]
  change ENNReal.ofReal ((stdMass ι)⁻¹ * stdMass ι) = 1
  rw [inv_mul_cancel₀ (stdMass_pos (ι := ι)).ne', ENNReal.ofReal_one]

variable {X Y E : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [PseudoMetrizableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] [PseudoMetrizableSpace Y]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [PseudoMetrizableSpace E]

/-- The law of ((x, e(√(2 s x) ξ)), y) for (x,y) with law ν and ξ standard Gaussian. -/
def added (s : X → ι → ℝ) (e : (ι → ℝ) → E) (ν : Measure (X × Y)) : Measure ((X × E) × Y) :=
  (ν.prod (gauss ι)).map fun p => ((p.1.1, e (scale (s p.1.1) p.2)), p.1.2)

omit [SecondCountableTopology X] [PseudoMetrizableSpace X] [SecondCountableTopology Y]
  [PseudoMetrizableSpace Y] [SecondCountableTopology E] [PseudoMetrizableSpace E] [BorelSpace Y] in
theorem adding_measurable {s : X → ι → ℝ} {e : (ι → ℝ) → E} (hs : Continuous s) (he : Continuous e) :
    Measurable fun p : (X × Y) × (ι → ℝ) => ((p.1.1, e (scale (s p.1.1) p.2)), p.1.2) := by
  have hs' : Measurable fun p : (X × Y) × (ι → ℝ) => s p.1.1 :=
    hs.measurable.comp (measurable_fst.comp measurable_fst)
  exact ((measurable_fst.comp measurable_fst).prodMk (he.measurable.comp
    (scale_continuous.measurable.comp (hs'.prodMk measurable_snd)))).prodMk
      (measurable_snd.comp measurable_fst)

omit [SecondCountableTopology X] [PseudoMetrizableSpace X] [SecondCountableTopology Y]
  [PseudoMetrizableSpace Y] [SecondCountableTopology E] [PseudoMetrizableSpace E] [BorelSpace Y] in
theorem added_fst {s : X → ι → ℝ} {e : (ι → ℝ) → E} (hs : Continuous s) (he : Continuous e)
    (ν : Measure (X × Y)) [IsFiniteMeasure ν] :
    (added s e ν).map (fun p => (p.1.1, p.2)) = ν := by
  have h1 : Measurable fun p : (X × E) × Y => (p.1.1, p.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  unfold added
  rw [Measure.map_map h1 (adding_measurable hs he)]
  exact (Measure.map_fst_prod (μ := ν) (ν := gauss ι)).trans (by simp)

/-- Weak convergence to the law with added Gaussian variables from product tests. -/
theorem added_limit {s : X → ι → ℝ} {e : (ι → ℝ) → E} (hs : Continuous s) (he : Continuous e)
    {ν : Measure (X × Y)} [IsFiniteMeasure ν] {μ : ℕ → Measure ((X × E) × Y)}
    [∀ j, IsFiniteMeasure (μ j)]
    (h : ∀ (φ : X × E → ℝ) (ψ : Y → ℝ), Unit01 φ → Unit01 ψ → Tendsto
      (fun j => ∫ p, φ p.1 * ψ p.2 ∂μ j) atTop
      (𝓝 (∫ p, ψ p.2 * mean (s p.1) (fun z => φ (p.1, e z)) ∂ν))) :
    S03.WeakLimit μ (added s e ν) := by
  have hfin : IsFiniteMeasure (added s e ν) := by unfold added; infer_instance
  refine weak_of_products fun φ ψ hφ hψ => ?_
  have hm := adding_measurable (Y := Y) hs he
  have hfm : Measurable fun p : (X × E) × Y => φ p.1 * ψ p.2 :=
    (hφ.1.measurable.comp measurable_fst).mul (hψ.1.measurable.comp measurable_snd)
  have hb : ∀ p : (X × E) × Y, ‖φ p.1 * ψ p.2‖ ≤ 1 := fun p => by
    have := (hφ.2 p.1); have := (hψ.2 p.2)
    rw [Real.norm_of_nonneg (by nlinarith)]
    nlinarith
  have e1 : ∫ p, φ p.1 * ψ p.2 ∂added s e ν =
      ∫ p, ψ p.2 * mean (s p.1) (fun z => φ (p.1, e z)) ∂ν := by
    unfold added
    have i : Integrable (fun p : (X × Y) × (ι → ℝ) =>
        φ (p.1.1, e (scale (s p.1.1) p.2)) * ψ p.1.2) (ν.prod (gauss ι)) :=
      Integrable.of_bound (hfm.comp hm).aestronglyMeasurable 1 (.of_forall fun p =>
        hb ((p.1.1, e (scale (s p.1.1) p.2)), p.1.2))
    rw [integral_map hm.aemeasurable hfm.aestronglyMeasurable]
    refine (integral_prod _ i).trans ?_
    refine integral_congr_ae (.of_forall fun p => ?_)
    change ∫ ξ, φ (p.1, e (scale (s p.1) ξ)) * ψ p.2 ∂gauss ι = ψ p.2 *
      ((stdMass ι)⁻¹ * ∫ ξ, φ (p.1, e (scale (s p.1) ξ)) * std ξ)
    rw [integral_mul_const, gauss_integral, mul_comm]
  rw [e1]
  exact h φ ψ hφ hψ

#print axioms added_limit
#print axioms added_fst
end CriticalFK.P1299
