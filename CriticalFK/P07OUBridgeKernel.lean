import CriticalFK.P07OUBridge

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace CriticalFK.P07.OU

def bridgeCov (κ w s t : ℝ) : ℝ :=
  covariance κ s t - ∑ b : Bool, coefficient κ w s b * coefficient κ w t b

theorem covariance_bridges {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) (s t : ℝ) :
    cov[fun Y => bridge n w Y s, fun Y => bridge n w Y t; unitLaw n] =
      bridgeCov n w s t := by
  change cov[fun Y => bridge n w Y s,
    fun Y => Y t - ∑ b : Bool, coefficient n w t b * endpoint n w Y b; unitLaw n] = _
  rw [ProbabilityTheory.covariance_fun_sub_right (bridge_memLp hn w s)
    ((unitLaw_spec hn).memLp t)
    (MeasureTheory.memLp_finsetSum _ fun b _ => (endpoint_memLp hn w b).const_mul _),
    ProbabilityTheory.covariance_fun_sum_right
      (fun b => (endpoint_memLp hn w b).const_mul _) (bridge_memLp hn w s)]
  simp only [ProbabilityTheory.covariance_const_mul_right, covariance_bridge_endpoint hn hw,
    mul_zero, Finset.sum_const_zero, sub_zero]
  rw [ProbabilityTheory.covariance_comm]
  change cov[fun Y => Y t,
    fun Y => Y s - ∑ b : Bool, coefficient n w s b * endpoint n w Y b; unitLaw n] = _
  rw [ProbabilityTheory.covariance_fun_sub_right ((unitLaw_spec hn).memLp t)
    ((unitLaw_spec hn).memLp s)
    (MeasureTheory.memLp_finsetSum _ fun b _ => (endpoint_memLp hn w b).const_mul _),
    ProbabilityTheory.covariance_fun_sum_right
      (fun b => (endpoint_memLp hn w b).const_mul _) ((unitLaw_spec hn).memLp t)]
  simp only [ProbabilityTheory.covariance_const_mul_right, covariance_coord_endpoint hn,
    (unitLaw_spec hn).cov, bridgeCov, covariance_symm (n : ℝ) t s]

theorem endpoint_interpolation {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (t : ℝ) :
    correlation κ w * coefficient κ w t false +
      scale κ w * coefficient κ w t true = covariance κ t w := by
  simp only [coefficient, Bool.false_eq_true, ↓reduceIte]
  have hs := ne_of_gt (scale_pos hκ hw)
  field_simp
  ring

/-- Between disjoint bands the entire covariance passes through the endpoint
coordinates. This is the finite-rank content of the OU Markov property. -/
theorem cross_kernel {κ w a b s t : ℝ} (hκ : 0 < κ) (hw : 0 < w)
    (hab : a + w ≤ b) (hs : s ∈ Set.Icc 0 w) (ht : t ∈ Set.Icc 0 w) :
    covariance κ (a + s) (b + t) =
      ∑ u : Bool, ∑ v : Bool,
        coefficient κ w s u * endpointCov κ w a b u v * coefficient κ w t v := by
  have hi := endpoint_interpolation hκ hw s
  have he : covariance κ (a + s) (b + t) =
      covariance κ s w * Real.exp (-κ * (b - a - w)) * covariance κ t 0 := by
    unfold covariance
    rw [abs_of_nonpos (by linarith [hs.2, ht.1] : a + s - (b + t) ≤ 0),
      abs_of_nonpos (by linarith [hs.2] : s - w ≤ 0),
      abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - 0), ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  simp only [Fintype.sum_bool, endpointCov_ordered hκ hw hab, Bool.false_eq_true,
    ↓reduceIte, mul_zero, zero_mul, zero_add, add_zero]
  calc
    _ = (correlation κ w * coefficient κ w s false +
        scale κ w * coefficient κ w s true) * Real.exp (-κ * (b - a - w)) *
          coefficient κ w t false := by rw [hi]; rfl
    _ = _ := by ring

end CriticalFK.P07.OU
