import CriticalFK.P208CountRigidity
import CriticalFK.P208LoopMarkov
import Mathlib.Probability.Kernel.CompProdEqIff

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric
open scoped ENNReal
namespace CriticalFK.P208

/-- Constant finite cutoffs determine a finite kernel almost everywhere.
The expectation of the original kernel need not be assumed finite. -/
theorem kernel_constant_of_capped_products {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace.CountableOrCountablyGenerated X Z]
    {μ : Measure X} [IsProbabilityMeasure μ] (K : Kernel X Z)
    (hfin : ∀ᵐ x ∂μ, K x univ < ∞)
    (hp : ∀ n : ℕ, μ.compProd (capKernel K n) =
      μ.prod (μ.compProd (capKernel K n)).snd) :
    ∃ ν : Measure Z, IsFiniteMeasure ν ∧ ∀ᵐ x ∂μ, K x = ν := by
  have ha (n : ℕ) : ∀ᵐ x ∂μ,
      capKernel K n x = (μ.compProd (capKernel K n)).snd := by
    have he : μ.compProd (capKernel K n) =
        μ.compProd (Kernel.const X (μ.compProd (capKernel K n)).snd) := by
      rw [Measure.compProd_const]
      exact hp n
    exact Kernel.ae_eq_of_compProd_eq he
  have hall := hfin.and (ae_all_iff.2 ha)
  obtain ⟨x₀, hx₀fin, hx₀⟩ := hall.exists
  refine ⟨K x₀, ⟨hx₀fin⟩, ?_⟩
  filter_upwards [hall] with x hx
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (max_lt hx.1 hx₀fin).ne
  have hxN : K x univ ≤ N := (le_max_left _ _).trans hN.le
  have hx₀N : K x₀ univ ≤ N := (le_max_right _ _).trans hN.le
  rw [← capKernel_eq_of_mass_le K N hxN,
    ← capKernel_eq_of_mass_le K N hx₀N, hx.2 N, hx₀ N]

/-- A finite counting observation which is local outside every compact
fresh-domain test is conditionally constant. Local versions need not
have a uniform mass bound or even be s-finite away from the original law. -/
theorem gaussian_count_constant_of_local_versions {U W : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U)
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hH : InnerProductSpace.HarmonicOnNhd m (points W))
    (hκ : P201.Chars κ m W) (B : ℕ → Window)
    (hB : ∀ n, B n ≤ W) (hne : ∀ n, (points (B n)).Nonempty)
    (hex : ∀ S : Set ℂ, IsCompact S → S ⊆ points W →
      ∀ᶠ n in atTop, S ⊆ points (B n))
    {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountableOrCountablyGenerated (Fld U) Z]
    (K : Kernel (Fld U) Z) (hfin : ∀ᵐ T ∂κ, K T univ < ∞)
    (hlocal : ∀ n, ∃ C : Window, C ≤ U ∧ Disjoint (points C) (points (B n)) ∧
      ∃ L : Kernel (Fld C) Z, ∀ᵐ T ∂κ, K T = L (restrictField C T)) :
    ∃ ν : Measure Z, IsFiniteMeasure ν ∧ ∀ᵐ T ∂κ, K T = ν := by
  apply kernel_constant_of_capped_products K hfin
  intro n
  apply gaussian_count_product_of_local_versions hU hWU hm hH hκ B hB hne hex
  intro k
  obtain ⟨C, hCU, hCB, L, he⟩ := hlocal k
  refine ⟨C, hCU, hCB, capKernel L n, inferInstance, ?_⟩
  filter_upwards [he] with T hT using capKernel_congr hT n

end CriticalFK.P208
