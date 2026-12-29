import CriticalFK.P206CollarProduct
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Measurable truncations of bounds on a conditional collar law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace CriticalFK.P206

/-- Domination of finite kernels is a measurable condition on their parameter.
This allows a density bound depending on an observed shape to be truncated
without inspecting the unobserved field. -/
theorem measurableSet_kernel_le
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace.CountablyGenerated B]
    (K L : Kernel A B) [IsFiniteKernel K] [IsFiniteKernel L] :
    MeasurableSet {a | K a ≤ L a} := by
  have he : {a | K a ≤ L a} =
      {a | K a ≪ L a} ∩ {a | L a {b | 1 < K.rnDeriv L a b} = 0} := by
    ext a
    change _ ↔ _ ∧ _
    have hr := Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := L) (a := a)
    have hh : (∀ᵐ b ∂L a, (K a).rnDeriv (L a) b ≤ 1) ↔
        L a {b | 1 < K.rnDeriv L a b} = 0 := by
      have he := eventually_congr (hr.mono fun b hb =>
        show ((K a).rnDeriv (L a) b ≤ 1) ↔ K.rnDeriv L a b ≤ 1 by rw [hb])
      exact he.trans (by simp only [ae_iff, not_le])
    constructor
    · intro h
      exact ⟨Measure.absolutelyContinuous_of_le h,
        hh.mp (Measure.rnDeriv_le_one_of_le h)⟩
    · rintro ⟨hac, hzero⟩
      exact (Measure.rnDeriv_le_one_iff_le hac).mp (hh.mpr hzero)
  rw [he]
  exact (Kernel.measurableSet_absolutelyContinuous K L).inter
    ((Kernel.measurable_kernel_prodMk_left (κ := L)
      (measurableSet_lt measurable_const (Kernel.measurable_rnDeriv K L)))
        (measurableSet_singleton 0))

/-- Every finite pointwise domination constant is captured by one of
countably many measurable bounds. -/
theorem measurable_domination_windows
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace.CountablyGenerated B]
    (K : Kernel A B) [IsFiniteKernel K] (ν : Measure B) [IsFiniteMeasure ν] :
    ∃ E : ℕ → Set A, (∀ n, MeasurableSet (E n)) ∧
      (∀ n a, a ∈ E n ↔ K a ≤ (n : ℝ≥0∞) • ν) ∧
      ∀ a, (∃ c : ℝ≥0∞, c < ∞ ∧ K a ≤ c • ν) → ∃ n, a ∈ E n := by
  refine ⟨fun n => {a | K a ≤ (n : ℝ≥0∞) • ν}, ?_, fun _ _ => Iff.rfl, ?_⟩
  · intro n
    let : IsFiniteMeasure ((n : ℝ≥0∞) • ν) :=
      ⟨by simp only [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
    exact measurableSet_kernel_le K (Kernel.const A ((n : ℝ≥0∞) • ν))
  · rintro a ⟨c, hc, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt c.toReal
    have hn : c ≤ (n : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hc.ne]
      exact_mod_cast ENNReal.ofReal_le_ofReal hn.le
    exact ⟨n, h.trans (by intro S; simpa [mul_comm] using mul_le_mul_right hn (ν S))⟩

/-- Integrating a uniformly bounded conditional collar law over a shape
window gives the bound needed in the product rectangle estimate. -/
theorem collar_marginal_le_of_conditional_bound
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (K : Kernel A B) [IsSFiniteKernel K]
    (ν : Measure B) {E : Set A} (c : ℝ≥0∞)
    (h : ∀ᵐ a ∂μ.restrict E, K a ≤ c • ν) :
    (((μ.restrict E).compProd K).map Prod.snd) ≤ (μ E * c) • ν := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.map_apply measurable_snd hS,
    Measure.compProd_apply (measurable_snd hS)]
  change (∫⁻ a, K a S ∂μ.restrict E) ≤ _
  calc
    _ ≤ ∫⁻ _, c * ν S ∂μ.restrict E :=
      lintegral_mono_ae (h.mono fun a ha => ha S)
    _ = _ := by simp [Measure.smul_apply, mul_comm, mul_left_comm, mul_assoc]

end CriticalFK.P206
