import CriticalFK.P206GaussianLimit
import IGBlueprint.Lib.N21_2KernelMean

/-! A measurable distributional mean for the limiting Gaussian kernels.
All almost-everywhere intersections below are countable. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal
namespace CriticalFK.P206
open Lib.N21_2 LQGMetric

/-- Scalar Gaussian laws determine the canonical kernel mean at each test.
The exceptional set may depend on that test. -/
theorem gaussian_kernel_mean {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Window} (K : Kernel Ω (Fld U)) [IsMarkovKernel K]
    (h : ∀ φ : Test U, ∀ᵐ x ∂P,
      ∃ a v, (K x).map (fun g => g φ) = gaussianReal a v)
    (φ : Test U) :
    ∀ᵐ x ∂P, ∀ a v, (K x).map (fun g => g φ) = gaussianReal a v →
      kernelMean U K x φ = a := by
  obtain ⟨c, hc⟩ := exists_comb_tendsto_all φ
  filter_upwards [ae_all_iff.2 (fun j : CoordJ => h (comb U j)),
    ae_all_iff.2 (fun n => h (comb U (c n) - φ))] with x hcoord hdiff
  intro a v hφ
  exact kernelMean_test hcoord φ hφ c hc hdiff

/-- A family of Gaussian scalar limits has one measurable distributional
mean. No integrability of the original, possibly biased, field is assumed. -/
theorem gaussian_kernel_limit_mean {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Window} (K : Kernel Ω (Fld U)) [IsMarkovKernel K]
    {Z : ℕ → Ω → Fld U} {v : Test U → Ω → ℝ≥0}
    (h : ∀ φ : Test U, ∀ᵐ x ∂P, ∃ a,
      Tendsto (fun n => Z n x φ) atTop (𝓝 a) ∧
      (K x).map (fun g => g φ) = gaussianReal a (v φ x)) :
    ∃ M : Ω → Fld U, Measurable M ∧ ∀ φ : Test U, ∀ᵐ x ∂P,
      Tendsto (fun n => Z n x φ) atTop (𝓝 (M x φ)) ∧
      (K x).map (fun g => g φ) = gaussianReal (M x φ) (v φ x) := by
  refine ⟨kernelMean U K, measurable_kernelMean U K, fun φ => ?_⟩
  have hg : ∀ ψ : Test U, ∀ᵐ x ∂P,
      ∃ a w, (K x).map (fun g => g ψ) = gaussianReal a w := by
    intro ψ
    filter_upwards [h ψ] with x hx
    obtain ⟨a, -, ha⟩ := hx
    exact ⟨a, v ψ x, ha⟩
  filter_upwards [h φ, gaussian_kernel_mean K hg φ] with x hx hm
  obtain ⟨a, ht, ha⟩ := hx
  rw [hm a (v φ x) ha]
  exact ⟨ht, ha⟩

end CriticalFK.P206
