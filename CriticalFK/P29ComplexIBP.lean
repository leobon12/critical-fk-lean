import CriticalFK.P29IntervalIBP
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Set MeasureTheory Filter Topology

namespace CriticalFK.P29

/-- The scalar integration by parts identity applied to a real linear coordinate. -/
theorem interval_integration_by_parts_coordinate {f g : ℝ → ℂ} {φ ψ : ℝ → ℝ}
    {a b : ℝ} (L : ℂ →L[ℝ] ℝ)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hφ : AbsolutelyContinuousOnInterval φ a b)
    (ha : φ a = 0) (hb : φ b = 0)
    (hg : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc a b → HasDerivAt f (g t) t)
    (hψ : ∀ t ∈ uIoc a b, HasDerivAt φ (ψ t) t)
    (hleft : IntervalIntegrable (fun t => ψ t • f t) volume a b)
    (hright : IntervalIntegrable (fun t => φ t • g t) volume a b) :
    L (∫ t in a..b, ψ t • f t) = -L (∫ t in a..b, φ t • g t) := by
  rw [← L.intervalIntegral_comp_comm hleft, ← L.intervalIntegral_comp_comm hright]
  simp only [map_smul, smul_eq_mul]
  apply interval_integration_by_parts_ac
    (L.lipschitzWith.comp_absolutelyContinuousOnInterval hf) hφ ha hb
  · filter_upwards [hg] with t ht htI
    exact L.hasFDerivAt.comp_hasDerivAt t (ht htI)
  · exact hψ

/-- Integration by parts along an absolutely continuous complex-valued line. -/
theorem interval_integration_by_parts_complex {f g : ℝ → ℂ} {φ ψ : ℝ → ℝ}
    {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hφ : AbsolutelyContinuousOnInterval φ a b)
    (ha : φ a = 0) (hb : φ b = 0)
    (hg : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc a b → HasDerivAt f (g t) t)
    (hψ : ∀ t ∈ uIoc a b, HasDerivAt φ (ψ t) t)
    (hleft : IntervalIntegrable (fun t => ψ t • f t) volume a b)
    (hright : IntervalIntegrable (fun t => φ t • g t) volume a b) :
    (∫ t in a..b, ψ t • f t) = -(∫ t in a..b, φ t • g t) := by
  apply Complex.ext
  · exact interval_integration_by_parts_coordinate Complex.reCLM hf hφ ha hb hg hψ hleft hright
  · exact interval_integration_by_parts_coordinate Complex.imCLM hf hφ ha hb hg hψ hleft hright

/-- A compactly supported test turns the interval identity into a whole-line identity. -/
theorem line_integration_by_parts_complex {f g : ℝ → ℂ} {φ ψ : ℝ → ℝ}
    {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hφ : AbsolutelyContinuousOnInterval φ a b)
    (hsφ : Function.support φ ⊆ Ioo a b) (hsψ : Function.support ψ ⊆ Ioo a b)
    (hg : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc a b → HasDerivAt f (g t) t)
    (hψ : ∀ t ∈ uIoc a b, HasDerivAt φ (ψ t) t)
    (hleft : Integrable (fun t => ψ t • f t))
    (hright : Integrable (fun t => φ t • g t)) :
    (∫ t, ψ t • f t) = -(∫ t, φ t • g t) := by
  have ha : φ a = 0 := by
    by_contra h
    exact (lt_irrefl a) (hsφ h).1
  have hb : φ b = 0 := by
    by_contra h
    exact (lt_irrefl b) (hsφ h).2
  have hl : Function.support (fun t => ψ t • f t) ⊆ Ioc a b :=
    (Function.support_smul_subset_left _ _).trans (hsψ.trans Ioo_subset_Ioc_self)
  have hr : Function.support (fun t => φ t • g t) ⊆ Ioc a b :=
    (Function.support_smul_subset_left _ _).trans (hsφ.trans Ioo_subset_Ioc_self)
  have hh := interval_integration_by_parts_complex hf hφ ha hb hg hψ
    hleft.intervalIntegrable hright.intervalIntegrable
  simpa only [intervalIntegral.integral_eq_integral_of_support_subset hl,
    intervalIntegral.integral_eq_integral_of_support_subset hr] using hh

end CriticalFK.P29
