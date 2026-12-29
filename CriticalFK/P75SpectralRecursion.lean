import CriticalFK.P75ReflectedIntegral
import CriticalFK.P75SpectralPositivity

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal
namespace CriticalFK.P75
open F10

/-- The critical integral satisfies the full recursion, including the signed
spectral part and both indices in the ring sum. -/
theorem criticalMoment_succ_recursion (p : ℕ) :
    criticalMoment (p+1) =
      (1/8)*(∑ i ∈ Finset.range p, criticalMoment i*criticalMoment (p-1-i)) +
      (1/4)*∑' n : ℕ × ℕ, (nbKernel n.1 n.2 : ℝ)*criticalMoment (p+n.1)*criticalMoment n.2 := by
  have hw := critical_weak_moment p
  have he : (fun u : ℝ => zeroDiskDensity u*(1-π/2*u)^p*(2*π-π^2*u-reflectedDisk u)) =
      (fun u => (2*π)*(zeroDiskDensity u*(1-π/2*u)^(p+1))-
        zeroDiskDensity u*(1-π/2*u)^p*reflectedDisk u) := by
    funext u
    rw [pow_succ]
    ring
  rw [he, integral_sub ((wholeMoment_integrable (π/2) (p+1)).const_mul (2*π))
    (weighted_reflected_integrable p), integral_const_mul] at hw
  change 2*((2*π)*wholeMoment (π/2) (p+1)-_) = _ at hw
  rw [wholeMoment_eq] at hw
  have hs := (wholeReflected_series p).tsum_eq
  rw [wholeReflected_iterated] at hs
  have hs' := congrArg (fun x : ℝ => π*x) hs
  have hc : π*(2/π) = (2:ℝ) := by field_simp
  rw [← mul_assoc,hc] at hs'
  apply (mul_left_cancel₀ pi_ne_zero)
  linear_combination hw/4-hs'/4

end CriticalFK.P75
