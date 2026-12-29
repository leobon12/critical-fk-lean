import CriticalFK.F03Definitions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma complexSqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  exact Complex.cpow_nat_inv_pow z (by norm_num : (2 : ℕ) ≠ 0)

lemma complexSqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h
  have hs := complexSqrt_sq z
  rw [h, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hs
  exact hz hs.symm

lemma norm_complexSqrt (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  have h : ‖Complex.sqrt z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, complexSqrt_sq]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

lemma complexSqrt_ofReal {x : ℝ} (hx : 0 ≤ x) : Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, Complex.ofReal_re,
    Complex.ofReal_im, le_refl, ite_true, sub_self, zero_div, Real.sqrt_zero,
    Complex.ofReal_zero, mul_zero, add_zero]
  congr 2
  ring

lemma complexSqrt_measurable : Measurable Complex.sqrt := by
  have he : Complex.sqrt = (fun z : ℂ =>
      (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) +
      (if 0 ≤ z.im then 1 else -1) * (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ) * Complex.I) := by
    funext z
    exact Complex.sqrt_eq_real_add_ite
  rw [he]
  have hm : Measurable (fun z : ℂ => if 0 ≤ z.im then (1 : ℂ) else -1) :=
    Measurable.ite (isClosed_le continuous_const Complex.continuous_im).measurableSet
      measurable_const measurable_const
  exact (by fun_prop : Measurable (fun z : ℂ => (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ))).add
    ((hm.mul (by fun_prop)).mul_const Complex.I)

lemma complexSqrt_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt z)) z := by
  have h := Complex.hasDerivAt_sqrt hz
  have h2 := h.fun_pow 2
  have he : (fun z : ℂ => Complex.sqrt z ^ 2) = id := funext complexSqrt_sq
  rw [he] at h2
  have hv := h2.unique (hasDerivAt_id z)
  have hzn : z ≠ 0 := by
    intro hzero
    subst z
    simpa using hz
  have hn := complexSqrt_ne_zero hzn
  apply h.congr_deriv
  norm_num at hv
  apply (eq_div_iff (mul_ne_zero (by norm_num) hn)).mpr
  simpa only [neg_div, mul_assoc, mul_comm, mul_left_comm] using hv

end CriticalFK.F03
