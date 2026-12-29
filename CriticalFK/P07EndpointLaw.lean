import CriticalFK.P07EndpointBounds
import CriticalFK.P07GaussianCoordinates
import CriticalFK.P07OUBridgeLaw

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace CriticalFK.P07.OU
open MoT.S03F3

def leftWeight (κ w : ℝ) (b : Bool) : ℝ :=
  if b then -correlation κ w / scale κ w else 1
def rightWeight (κ w : ℝ) (b : Bool) : ℝ := if b then (scale κ w)⁻¹ else 0

def endpointAt (κ w a : ℝ) (Y : C(ℝ, ℝ)) (b : Bool) : ℝ :=
  leftWeight κ w b * Y a + rightWeight κ w b * Y (a + w)

theorem endpointAt_zero (κ w : ℝ) (Y : C(ℝ, ℝ)) (b : Bool) :
    endpointAt κ w 0 Y b = endpoint κ w Y b := by
  cases b <;> simp [endpointAt, leftWeight, rightWeight, endpoint, div_eq_mul_inv] <;> ring

theorem measurable_endpointAt (κ w a : ℝ) (b : Bool) :
    Measurable fun Y => endpointAt κ w a Y b :=
  ((measurable_coord a).const_mul _).add ((measurable_coord (a + w)).const_mul _)

theorem endpointAt_memLp {n : ℕ} (hn : 0 < n) (w a : ℝ) (b : Bool) :
    MemLp (fun Y => endpointAt n w a Y b) 2 (unitLaw n) :=
  (((unitLaw_spec hn).memLp a).const_mul _).add
    (((unitLaw_spec hn).memLp (a + w)).const_mul _)

theorem endpointAt_mean {n : ℕ} (hn : 0 < n) (w a : ℝ) (b : Bool) :
    ∫ Y, endpointAt n w a Y b ∂unitLaw n = 0 := by
  unfold endpointAt
  rw [integral_add ((((unitLaw_spec hn).memLp a).integrable one_le_two).const_mul _)
    ((((unitLaw_spec hn).memLp (a + w)).integrable one_le_two).const_mul _),
    integral_const_mul, integral_const_mul, (unitLaw_spec hn).mean, (unitLaw_spec hn).mean]
  ring

theorem covariance_two_values {n : ℕ} (hn : 0 < n) (p q r s a b c d : ℝ) :
    cov[fun Y : C(ℝ, ℝ) => p * Y a + q * Y b,
      fun Y => r * Y c + s * Y d; unitLaw n] =
      p * r * covariance n a c + p * s * covariance n a d +
      q * r * covariance n b c + q * s * covariance n b d := by
  have H := unitLaw_spec hn
  have hm (p t : ℝ) : MemLp (fun Y : C(ℝ, ℝ) => p * Y t) 2 (unitLaw n) :=
    (H.memLp t).const_mul p
  have h12 : MemLp (fun Y : C(ℝ, ℝ) => r * Y c + s * Y d) 2 (unitLaw n) :=
    (hm r c).add (hm s d)
  rw [covariance_fun_add_left (hm p a) (hm q b) h12,
    covariance_fun_add_right (hm p a) (hm r c) (hm s d),
    covariance_fun_add_right (hm q b) (hm r c) (hm s d)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, H.cov]
  ring

theorem covariance_endpointAt {n : ℕ} (hn : 0 < n) (w a b : ℝ) (u v : Bool) :
    cov[fun Y => endpointAt n w a Y u, fun Y => endpointAt n w b Y v; unitLaw n] =
      endpointCov n w a b u v := by
  unfold endpointAt
  rw [covariance_two_values hn]
  cases u <;> cases v <;> simp only [leftWeight, rightWeight, Bool.false_eq_true,
    ↓reduceIte, endpointCov] <;> ring

def endpointVector {m : ℕ} (κ w : ℝ) (a : Fin m → ℝ) (Y : C(ℝ, ℝ)) :
    EuclideanSpace ℝ (Fin m × Bool) := WithLp.toLp 2 (fun p => endpointAt κ w (a p.1) Y p.2)

theorem measurable_endpointVector {m : ℕ} (κ w : ℝ) (a : Fin m → ℝ) :
    Measurable (endpointVector κ w a) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m × Bool => ℝ)).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun p => measurable_endpointAt κ w (a p.1) p.2)

theorem endpointVector_gaussian {n : ℕ} (hn : 0 < n) {m : ℕ} (w : ℝ)
    (a : Fin m → ℝ) : HasGaussianLaw (endpointVector n w a) (unitLaw n) := by
  have hg := Gaussian.three_values (unitLaw_spec hn).gauss
    (fun p : Fin m × Bool => a p.1) (fun p => a p.1 + w) (fun _ => 0)
    (fun p => leftWeight n w p.2) (fun p => rightWeight n w p.2) (fun _ => 0)
  have he : IsGaussianProcess (fun (p : Fin m × Bool) Y => endpointAt n w (a p.1) Y p.2)
      (unitLaw n) := by
    simpa only [zero_mul, add_zero, endpointAt] using hg
  exact (Gaussian.finite_process he).map_equiv
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m × Bool => ℝ)).symm

def endpointsLaw (n : ℕ) {m : ℕ} (w : ℝ) (a : Fin m → ℝ) :
    Measure (EuclideanSpace ℝ (Fin m × Bool)) := (unitLaw n).map (endpointVector n w a)

instance endpointsLaw_probability (n : ℕ) {m : ℕ} (w : ℝ) (a : Fin m → ℝ) :
    IsProbabilityMeasure (endpointsLaw n w a) := by unfold endpointsLaw; infer_instance

theorem endpointsLaw_mean {n : ℕ} (hn : 0 < n) {m : ℕ} (w : ℝ) (a : Fin m → ℝ)
    (p : Fin m × Bool) : ∫ x : EuclideanSpace ℝ (Fin m × Bool), x p ∂endpointsLaw n w a = 0 := by
  rw [endpointsLaw, integral_map (measurable_endpointVector n w a).aemeasurable (by fun_prop)]
  exact endpointAt_mean hn w (a p.1) p.2

theorem endpointsLaw_covariance {n : ℕ} (hn : 0 < n) {m : ℕ} (w : ℝ) (a : Fin m → ℝ)
    (p q : Fin m × Bool) :
    cov[fun x : EuclideanSpace ℝ (Fin m × Bool) => x p, fun x => x q; endpointsLaw n w a] =
      (if p = q then 1 else 0) + endpointError n w a p q := by
  rw [endpointsLaw, covariance_map (by fun_prop) (by fun_prop)
    (measurable_endpointVector n w a).aemeasurable]
  change cov[fun Y => endpointAt n w (a p.1) Y p.2,
    fun Y => endpointAt n w (a q.1) Y q.2; unitLaw n] = _
  rw [covariance_endpointAt hn]
  simp only [endpointError, Matrix.one_apply]
  ring

theorem endpointsLaw_diagonal {n : ℕ} (hn : 0 < n) {m : ℕ} {w L : ℝ}
    (hw : 0 < w) (hL : 16 ≤ L) {a : Fin m → ℝ} (ha : SeparatedBands w L a) :
    endpointsLaw n w a = Gaussian.diagonalLaw
      (endpointError_hermitian n w a).eigenvectorBasis
      (fun i => 1 + (endpointError_hermitian n w a).eigenvalues i) := by
  have hκ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  haveI : IsGaussian (endpointsLaw n w a) := (endpointVector_gaussian hn w a).isGaussian_map
  apply Gaussian.eq_diagonalLaw
  · intro i
    have hh := (endpoint_spectral_bounds hκ hw hL ha).1 i
    linarith [neg_abs_le ((endpointError_hermitian n w a).eigenvalues i)]
  · exact Gaussian.mean_eq_zero_of_coordinates _ (endpointsLaw_mean hn w a)
  · intro x y
    rw [Gaussian.covariance_eq_matrix_of_coordinates _ _ (endpointsLaw_covariance hn w a),
      Gaussian.matrix_covariance_spectral (endpointError_hermitian n w a)]

/-- The actual joint endpoint law has the required modewise density. -/
theorem endpoints_density {n : ℕ} (hn : 0 < n) {m : ℕ} {w L : ℝ}
    (hw : 0 < w) (hL : 16 ≤ L) {a : Fin m → ℝ} (ha : SeparatedBands w L a) :
    ∃ q : EuclideanSpace ℝ (Fin m × Bool) → ℝ≥0∞, Measurable q ∧
      endpointsLaw n w a = (stdGaussian (EuclideanSpace ℝ (Fin m × Bool))).withDensity q ∧
      (∫⁻ x, q x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin m × Bool))) ≤
        ENNReal.ofReal (Real.exp (16 * (m : ℝ) * Real.exp (-2 * (n : ℝ) * L))) := by
  have hκ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  haveI : IsGaussian (endpointsLaw n w a) := (endpointVector_gaussian hn w a).isGaussian_map
  obtain ⟨q,hq,he,hb⟩ := Gaussian.centered_matrix_density_of_coordinates
    (endpointsLaw n w a) (endpointError n w a) (endpointError_hermitian n w a)
    (fun i => (endpointError_row_small hκ hw hL ha i).trans (by norm_num))
    (endpointsLaw_mean hn w a) (endpointsLaw_covariance hn w a)
  exact ⟨q,hq,he,hb.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (endpointError_square_sum hκ hw hL ha)))⟩

end CriticalFK.P07.OU
