import CriticalFK.P201GreenB

/-! P201: the Green variance is bounded by square integrals; cutoffs. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt
  LQGMetric.MarkovGauss LQGMetric.MarkovHarm QuantumZipper.GermZeroOne InteractingSLE.GFF
open scoped RealInnerProductSpace ENNReal

namespace CriticalFK.P201

theorem young {f φ : ℂ → ℝ} {S : Set ℂ} (hS : MeasurableSet S) {C : ℝ} (hC : 0 < C)
    (hf : Integrable fun z => f z ^ 2) (hφ : Integrable fun z => φ z ^ 2)
    (hfφ : Integrable fun z => f z * φ z) (zf : ∀ z ∉ S, f z = 0) :
    2 * ∫ z, f z * φ z ≤ C⁻¹ * (∫ z, f z ^ 2) + C * ∫ z in S, φ z ^ 2 := by
  have h1 : Integrable fun z => C⁻¹ * f z ^ 2 := hf.const_mul _
  have h2 : Integrable fun z => C * S.indicator (fun z => φ z ^ 2) z := (hφ.indicator hS).const_mul _
  have h3 : Integrable fun z => 2 * (f z * φ z) := hfφ.const_mul _
  have e : C⁻¹ * (∫ z, f z ^ 2) + C * ∫ z in S, φ z ^ 2 =
      ∫ z, (C⁻¹ * f z ^ 2 + C * S.indicator (fun z => φ z ^ 2) z) := by
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_indicator hS]
  rw [e, ← integral_const_mul]
  refine integral_mono h3 (h1.add h2) fun z => ?_
  show 2 * (f z * φ z) ≤ C⁻¹ * f z ^ 2 + C * S.indicator (fun z => φ z ^ 2) z
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]
    have h4 : 0 ≤ C⁻¹ * (f z - C * φ z) ^ 2 := mul_nonneg (inv_nonneg.2 hC.le) (sq_nonneg _)
    have h5 : C⁻¹ * (f z - C * φ z) ^ 2 = C⁻¹ * f z ^ 2 + C * φ z ^ 2 - 2 * (f z * φ z) := by
      field_simp; ring
    linarith
  · rw [indicator_of_notMem hz, zf z hz]; simp

theorem sq_int {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable fun z => f z ^ 2 := by
  have h1 : HasCompactSupport fun u => f u ^ 2 :=
    hc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have h2 : Continuous fun u => f u ^ 2 := hf.pow 2
  exact h2.integrable_of_hasCompactSupport h1

section
variable {U : Window} (hU : Bornology.IsBounded (points U))
include hU

/-- The variance is bounded by the square integral over the domain, uniformly in the domain. -/
theorem gv_le_l2 : ∃ C : ℝ, 0 < C ∧ ∀ W : Window, W ≤ U → ∀ φ : Test U,
    gv (W : Set ℂ) φ ≤ C * ∫ z in (W : Set ℂ), φ z ^ 2 := by
  obtain ⟨C, hC, hP⟩ := poincare hU
  refine ⟨C, hC, fun W hW φ => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨f, hf, h⟩ := dual_ge hU hW φ hε
  generalize gv (W : Set ℂ) φ = g at *
  have i1 := hP f (zs_mono (show (W : Set ℂ) ⊆ points U from hW) hf)
  have hWU : (W : Set ℂ) ⊆ points U := hW
  have hE : dirichletEnergyOn (points U) f = dirichletEnergyOn (W : Set ℂ) f := energy_sub hWU hf
  rw [hE] at i1
  have hfi : Integrable fun z => f z ^ 2 := sq_int hf.1.continuous hf.2.1
  have hc : Continuous (φ : ℂ → ℝ) := φ.continuous
  have hφs : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  generalize (φ : ℂ → ℝ) = p at *
  have hφi : Integrable fun z => p z ^ 2 := sq_int hc hφs
  have i2 := young W.isOpen.measurableSet hC hfi hφi (zs_int hf hc) fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h)
  have i3 : C⁻¹ * ∫ z, f z ^ 2 ≤ dirichletEnergyOn (W : Set ℂ) f := by
    rw [inv_mul_le_iff₀ hC]; exact i1
  linarith

end
end CriticalFK.P201
