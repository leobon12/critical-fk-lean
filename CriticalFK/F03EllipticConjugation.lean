import CriticalFK.F03InverseRegularity

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ComplexConjugate

namespace CriticalFK.F03

lemma complexSqrt_conj {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.sqrt (conj z) = conj (Complex.sqrt z) := by
  simpa only [Complex.sqrt, map_inv₀, map_ofNat] using
    Complex.conj_cpow z (2⁻¹ : ℂ) (Complex.slitPlane_arg_ne_pi hz)

lemma ellipticRadicand_conj (z : ℂ) (θ : ℝ) :
    ellipticRadicand (conj z) θ = conj (ellipticRadicand z θ) := by
  simp only [ellipticRadicand, map_add, map_mul, map_pow, Complex.conj_ofReal]

lemma complexJplus_conj {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    complexJplus (conj z) = conj (complexJplus z) := by
  change (2 / (π : ℂ)) * (∫ θ in 0..π/2, Complex.sqrt (ellipticRadicand (conj z) θ)) = _
  have he : (fun θ => Complex.sqrt (ellipticRadicand (conj z) θ)) =
      (fun θ => conj (Complex.sqrt (ellipticRadicand z θ))) := by
    funext θ
    rw [ellipticRadicand_conj, complexSqrt_conj (ellipticRadicand_mem_slitPlane hz θ)]
  rw [he, intervalIntegral.intervalIntegral_conj]
  simp only [complexJplus, ellipticRadicand, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal]

lemma complexJminus_conj {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    complexJminus (conj z) = conj (complexJminus z) := by
  change (2 / (π : ℂ)) * (∫ θ in 0..π/2, 1 / Complex.sqrt (ellipticRadicand (conj z) θ)) = _
  have he : (fun θ => 1 / Complex.sqrt (ellipticRadicand (conj z) θ)) =
      (fun θ => conj (1 / Complex.sqrt (ellipticRadicand z θ))) := by
    funext θ
    rw [ellipticRadicand_conj, complexSqrt_conj (ellipticRadicand_mem_slitPlane hz θ)]
    simp only [map_div₀, map_one]
  rw [he, intervalIntegral.intervalIntegral_conj]
  simp only [complexJminus, ellipticRadicand, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal]

lemma deltaOfSigma_conj {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deltaOfSigma (conj z) = conj (deltaOfSigma z) := by
  simp only [deltaOfSigma, complexJminus_conj hz, complexJplus_conj hz,
    map_mul, map_pow, map_div₀]

end CriticalFK.F03
