import CriticalFK.F03InverseRegularity
import CriticalFK.F03EllipticMomentFormula

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

def ellipticQ (z : ℂ) : ℂ :=
  ((1 + z) * complexJplus z - 2 * z * complexJminus z) / complexJplus z ^ 3

lemma complexJplus_deriv_eq {z : ℂ} (hz : z ∈ Complex.slitPlane) (h1 : z ≠ 1) :
    deriv complexJplus z = (complexJminus z - complexJplus z) / (2 * (1 - z)) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h1.symm))).mpr
  rw [mul_comm]
  exact complexJplus_ode hz

lemma complexJminus_deriv_eq {z : ℂ} (hz : z ∈ Complex.slitPlane) (h1 : z ≠ 1) :
    deriv complexJminus z = (z * complexJminus z - complexJplus z) / (2 * z * (1 - z)) := by
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.slitPlane_ne_zero hz))
    (sub_ne_zero.mpr h1.symm))).mpr
  rw [mul_comm]
  exact complexJminus_ode hz

/-- The derivative of the moment expression cancels the parameter-map derivative. -/
lemma ellipticQ_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) (h1 : z ≠ 1)
    (hp : complexJplus z ≠ 0) (hm : complexJminus z ≠ 0) :
    HasDerivAt ellipticQ (-3 * deriv deltaOfSigma z / (complexJplus z * complexJminus z)) z := by
  have hpd := (complexJplus_hasDerivAt hz).differentiableAt.hasDerivAt
  have hmd := (complexJminus_hasDerivAt hz).differentiableAt.hasDerivAt
  have hn := (((hasDerivAt_id z).const_add 1).mul hpd).sub
    (((hasDerivAt_id z).const_mul 2).mul hmd)
  convert! hn.div (hpd.fun_pow 3) (pow_ne_zero 3 hp) using 1
  dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
  rw [complexJplus_deriv_eq hz h1, complexJminus_deriv_eq hz h1,
    deltaOfSigma_deriv hz h1 hp]
  have hz0 := Complex.slitPlane_ne_zero hz
  have h1' : 1 - z ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp [hp, hm, hz0, h1']
  ring

lemma secondMomentCandidate_eq (σ : ℂ → ℂ) (z : ℂ) :
    secondMomentCandidate σ z = 8 / (1 - z) - (8 / 3) * ellipticQ (σ z) / (1 - z)^2 := by
  unfold secondMomentCandidate ellipticQ
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end CriticalFK.F03
