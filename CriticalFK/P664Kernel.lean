import CriticalFK.P664Resampling
import CriticalFK.S12StatementsMosaics
import ParameterizedWalk.Coupling.ContinuousConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Bounded counting kernels, null-set continuity and normalization. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace CriticalFK.P664
open S12

lemma weak_integral_ae_continuous {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → Measure X} {ν : Measure X}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (h : WeakLimit μ ν) {f : X → ℝ} (hm : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) (hc : ∀ᵐ x ∂ν, ContinuousAt f x) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  apply ParameterizedWalk.tendsto_integral_of_continuous_convergence
    (fun g => h g g.continuous g.isBounded_range)
    (S := fun _ => univ) (by simp) (fun _ => hm) hm (fun _ => hb) hb
    (N := {x | ¬ ContinuousAt f x}) (by simpa only [ae_iff] using hc)
  intro y hy u hu yk hk ht
  exact (not_not.mp hy).tendsto.comp ht

lemma normalize_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) :
    ∫ x, f x ∂normalizeRestriction μ univ = (μ univ).toReal⁻¹ * ∫ x, f x ∂μ := by
  by_cases h : 0 < μ univ
  · simp [normalizeRestriction, h, measure_lt_top, integral_smul_measure, ENNReal.toReal_inv]
  · have hz : μ = 0 := Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp (not_lt.mp h))
    simp [hz, normalizeRestriction]

lemma normalize_weak {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : ℕ → Measure X} {ν : Measure X}
    [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (h : WeakLimit μ ν) (hp : 0 < ν univ) :
    WeakLimit (fun n => normalizeRestriction (μ n) univ) (normalizeRestriction ν univ) := by
  have hm : Tendsto (fun n => ((μ n) univ).toReal) atTop (𝓝 ((ν univ).toReal)) := by
    simpa [measureReal_def] using h (fun _ => 1) continuous_const (Bornology.isBounded_singleton.subset (by rintro _ ⟨x, rfl⟩; rfl))
  intro f hf hb
  simp_rw [normalize_integral]
  exact (hm.inv₀ (ENNReal.toReal_ne_zero.mpr ⟨ne_of_gt hp, measure_ne_top _ _⟩)).mul (h f hf hb)

lemma conditional_weak {T R M : Type*}
    [MeasurableSpace T] [MeasurableSpace R] [MeasurableSpace M]
    [MetricSpace T] [MetricSpace R] [MetricSpace M]
    [BorelSpace T] [BorelSpace R] [BorelSpace M]
    [SecondCountableTopology T] [SecondCountableTopology R] [SecondCountableTopology M]
    (μ : ℕ → Measure (T × R)) (ν : Measure (T × R))
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (κ : Kernel T M) [IsFiniteKernel κ] (h : WeakLimit μ ν)
    (hc : ∀ f : ((T × R) × M) → ℝ, Continuous f → Bornology.IsBounded (range f) →
      ∀ᵐ tr ∂ν, ContinuousAt (fun x : T × R => ∫ m, f (x, m) ∂κ x.1) tr) :
    WeakLimit (fun n => conditionalRealization (μ n) κ) (conditionalRealization ν κ) := by
  intro f hf hb
  obtain ⟨C, hC0, hC⟩ := hb.exists_pos_norm_le
  have hbound : ∀ x, ‖f x‖ ≤ C := fun x => hC _ (mem_range_self x)
  let η : Kernel (T × R) M := κ.comap (Prod.fst : T × R → T) measurable_fst
  have hm : Measurable (fun x : T × R => ∫ m, f (x, m) ∂κ x.1) :=
    (hf.measurable.stronglyMeasurable.integral_kernel_prod_right' (κ := η)).measurable
  have hb' : ∀ x : T × R, |∫ m, f (x, m) ∂κ x.1| ≤ (κ.bound).toReal * C := by
    intro x
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ C * (κ x.1).real univ := norm_integral_le_of_norm_le_const (ae_of_all _ fun m => hbound (x, m))
      _ ≤ C * (κ.bound).toReal := mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono κ.bound_ne_top (κ.measure_le_bound _ _)) hC0.le
      _ = (κ.bound).toReal * C := mul_comm _ _
  have hi (ρ : Measure (T × R)) [IsProbabilityMeasure ρ] :
      ∫ x, f x ∂conditionalRealization ρ κ = ∫ x, ∫ m, f (x, m) ∂κ x.1 ∂ρ := by
    have : IsFiniteMeasure (conditionalRealization ρ κ) := by
      unfold conditionalRealization
      infer_instance
    exact Measure.integral_compProd (Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ hbound))
  simp_rw [hi]
  exact weak_integral_ae_continuous h hm hb' (hc f hf hb)

theorem U7_5a_of : S12.U7_5a := by
  intro T R M _ _ _ _ _ _ _ _ _ _ _ _ μ ν κ hμ hν hw hbound hc
  have := hμ
  have := hν
  have : IsFiniteKernel κ := by
    obtain ⟨C, hC⟩ := hbound
    exact ⟨⟨C, ENNReal.coe_lt_top, hC⟩⟩
  have hw' := conditional_weak μ ν κ hw hc
  refine ⟨hw', conditional_product ν κ, ?_⟩
  intro hp
  have (n : ℕ) : IsFiniteMeasure (conditionalRealization (μ n) κ) := by
    unfold conditionalRealization
    infer_instance
  have : IsFiniteMeasure (conditionalRealization ν κ) := by
    unfold conditionalRealization
    infer_instance
  exact normalize_weak hw' hp

#print axioms U7_5a_of
end CriticalFK.P664
