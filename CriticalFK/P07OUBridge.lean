import CriticalFK.P07OUKernel
import MoT.S03F3B
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace CriticalFK.P07.OU
open MoT.S03F3

def unitLaw (n : ℕ) : Measure C(ℝ, ℝ) := modeLaw (n : ℝ) n

instance unitLaw_probability (n : ℕ) : IsProbabilityMeasure (unitLaw n) := by
  unfold unitLaw modeLaw
  infer_instance

theorem unitLaw_spec {n : ℕ} (hn : 0 < n) : GPath (unitLaw n) (covariance n) := by
  have he : covO (n : ℝ) n = covariance (n : ℝ) := by
    funext s t
    simp [covO, covariance, hn.ne', neg_mul]
  rw [← he]
  exact gpath_mode (Nat.cast_nonneg n) hn

def endpoint (κ w : ℝ) (Y : C(ℝ, ℝ)) (b : Bool) : ℝ :=
  if b then (Y w - correlation κ w * Y 0) / scale κ w else Y 0

def coefficient (κ w t : ℝ) (b : Bool) : ℝ :=
  if b then (covariance κ t w - correlation κ w * covariance κ t 0) / scale κ w
  else covariance κ t 0

theorem continuous_coefficient (κ w : ℝ) (b : Bool) :
    Continuous fun t => coefficient κ w t b := by
  cases b <;> dsimp [coefficient, covariance] <;> fun_prop

def bridge (κ w : ℝ) (Y : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => Y t - ∑ b : Bool, coefficient κ w t b * endpoint κ w Y b,
    Y.continuous.sub (continuous_finset_sum _ fun b _ =>
      (continuous_coefficient κ w b).mul continuous_const)⟩

theorem measurable_endpoint (κ w : ℝ) (b : Bool) :
    Measurable fun Y => endpoint κ w Y b := by
  cases b
  · exact measurable_coord 0
  · exact ((measurable_coord w).sub ((measurable_coord 0).const_mul _)).div_const _

theorem measurable_bridge (κ w : ℝ) : Measurable (bridge κ w) := by
  apply measurable_pathMap
  intro t
  exact (measurable_coord t).sub (Finset.measurable_sum _ fun b _ =>
    (measurable_endpoint κ w b).const_mul _)

theorem endpoint_memLp {n : ℕ} (hn : 0 < n) (w : ℝ) (b : Bool) :
    MemLp (fun Y => endpoint n w Y b) 2 (unitLaw n) := by
  have H := unitLaw_spec hn
  cases b
  · exact H.memLp 0
  · simpa only [endpoint, ↓reduceIte, div_eq_mul_inv, Pi.sub_apply] using
      ((H.memLp w).sub ((H.memLp 0).const_mul (correlation n w))).mul_const (scale n w)⁻¹

theorem bridge_memLp {n : ℕ} (hn : 0 < n) (w t : ℝ) :
    MemLp (fun Y => bridge n w Y t) 2 (unitLaw n) := by
  exact ((unitLaw_spec hn).memLp t).sub
    (memLp_finsetSum _ fun b _ => (endpoint_memLp hn w b).const_mul _)

theorem covariance_coord_endpoint {n : ℕ} (hn : 0 < n) (w t : ℝ) (b : Bool) :
    cov[fun Y : C(ℝ, ℝ) => Y t, fun Y => endpoint n w Y b; unitLaw n] =
      coefficient n w t b := by
  have H := unitLaw_spec hn
  cases b
  · exact H.cov t 0
  · simp only [endpoint, coefficient, ↓reduceIte]
    rw [covariance_fun_div_right,
      covariance_fun_sub_right (H.memLp t) (H.memLp w) ((H.memLp 0).const_mul _),
      covariance_const_mul_right, H.cov, H.cov]

theorem covariance_endpoints {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w)
    (b c : Bool) :
    cov[fun Y => endpoint n w Y b, fun Y => endpoint n w Y c; unitLaw n] =
      if b = c then 1 else 0 := by
  have H := unitLaw_spec hn
  have hκ : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : covariance (n : ℝ) w 0 = correlation n w := by
    rw [covariance_symm]
    simpa using covariance_width hw.le (n : ℝ) 0
  have hs := scale_sq hκ hw
  have hs0 := ne_of_gt (scale_pos hκ hw)
  cases b
  · rw [show (fun Y => endpoint n w Y false) = (fun Y : C(ℝ, ℝ) => Y 0) from rfl,
      covariance_coord_endpoint hn]
    cases c
    · simp [coefficient, covariance_self]
    · simp [coefficient, covariance_symm (n : ℝ) 0 w, he, covariance_self]
  · change cov[fun Y : C(ℝ, ℝ) => (Y w - correlation n w * Y 0) / scale n w,
      fun Y => endpoint n w Y c; unitLaw n] = _
    rw [covariance_fun_div_left,
      covariance_fun_sub_left (H.memLp w) ((H.memLp 0).const_mul _) (endpoint_memLp hn w c),
      covariance_const_mul_left, covariance_coord_endpoint hn, covariance_coord_endpoint hn]
    cases c
    · simp [coefficient, he, covariance_self]
    · simp only [coefficient, ↓reduceIte, covariance_self,
        show covariance (n : ℝ) 0 w = correlation n w by
          simpa using covariance_width hw.le (n : ℝ) 0, he]
      field_simp
      nlinarith

theorem covariance_bridge_endpoint {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w)
    (t : ℝ) (b : Bool) :
    cov[fun Y => bridge n w Y t, fun Y => endpoint n w Y b; unitLaw n] = 0 := by
  change cov[fun Y => Y t - ∑ c : Bool, coefficient n w t c * endpoint n w Y c,
    fun Y => endpoint n w Y b; unitLaw n] = _
  rw [covariance_fun_sub_left ((unitLaw_spec hn).memLp t)
    (memLp_finsetSum _ fun c _ => (endpoint_memLp hn w c).const_mul _)
    (endpoint_memLp hn w b), covariance_coord_endpoint hn,
    covariance_fun_sum_left (fun c => (endpoint_memLp hn w c).const_mul _)
      (endpoint_memLp hn w b)]
  simp only [covariance_const_mul_left, covariance_endpoints hn hw]
  simp

end CriticalFK.P07.OU
