import CriticalFK.P33Decay
import Mathlib.Analysis.Real.Pi.Bounds

/-! Pointwise limits of the characteristic powers and their majorant. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
namespace CriticalFK.P33

variable {w : ℤ → ℝ}

lemma pow_tendsto {ι : Type*} {l : Filter ι} {n : ι → ℕ} {x : ι → ℂ} {a : ℂ}
    (hx : Tendsto x l (𝓝 0)) (h : Tendsto (fun i => (n i : ℂ) * x i) l (𝓝 a)) :
    Tendsto (fun i => (1 - x i) ^ n i) l (𝓝 (Complex.exp (-a))) := by
  have hsmall : ∀ᶠ i in l, ‖x i‖ < 1 / 2 := by
    have := hx.norm; rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have hr : Tendsto (fun i => (n i : ℂ) * (Complex.log (1 + -x i) - -x i)) l (𝓝 0) := by
    have h1 : Tendsto (fun i => ‖(n i : ℂ) * x i‖ * ‖x i‖) l (𝓝 0) := by
      simpa using h.norm.mul hx.norm
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hsmall] with i hi
    have h2 := Complex.norm_log_one_add_sub_self_le (z := -x i) (by rw [norm_neg]; linarith)
    rw [norm_neg] at h2
    have h3 : (1 - ‖x i‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    rw [norm_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (norm_nonneg _)
    nlinarith [sq_nonneg ‖x i‖, norm_nonneg (x i), mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖x i‖)]
  have hs := h.neg.add hr
  rw [add_zero] at hs
  refine ((Complex.continuous_exp.tendsto _).comp hs).congr' ?_
  filter_upwards [hsmall] with i hi
  have hne : (1 - x i) ≠ 0 := by
    intro h0
    have : x i = 1 := (sub_eq_zero.1 h0).symm
    rw [this, norm_one] at hi; norm_num at hi
  simp only [Function.comp_apply]
  rw [show -((n i : ℂ) * x i) + n i * (Complex.log (1 + -x i) - -x i) = n i * Complex.log (1 - x i) by
    rw [← sub_eq_add_neg 1 (x i)]; ring, Complex.exp_nat_mul, Complex.exp_log hne]

/-- The two-sided form of the asymptotics at zero. -/
lemma LogTail.defect_norm (h : LogTail w) {η : ℝ} (hη : 0 < η) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ, 0 < |θ| → |θ| ≤ θ₀ →
      ‖(1 / 2 - symb w θ) - ((1 / Real.pi * (|θ| * Real.log (1 / |θ|)) : ℝ) : ℂ)‖ ≤
        η * (|θ| * Real.log (1 / |θ|)) := by
  obtain ⟨θ₁, h1, H1⟩ := h.defect_re (half_pos hη)
  obtain ⟨θ₂, h2, H2⟩ := h.defect_im (half_pos hη)
  refine ⟨min θ₁ θ₂, lt_min h1 h2, fun θ h0 hθ => ?_⟩
  have a1 := H1 _ h0 (hθ.trans (min_le_left _ _))
  have a2 := H2 _ h0 (hθ.trans (min_le_right _ _))
  have key : ‖(1 / 2 - symb w |θ|) - ((1 / Real.pi * (|θ| * Real.log (1 / |θ|)) : ℝ) : ℂ)‖ ≤
      η * (|θ| * Real.log (1 / |θ|)) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    linarith
  rcases abs_choice θ with e | e
  · rw [e] at key ⊢; exact key
  · have e2 : (1 / 2 - symb w θ) - ((1 / Real.pi * (|θ| * Real.log (1 / |θ|)) : ℝ) : ℂ) =
        (starRingEnd ℂ) ((1 / 2 - symb w |θ|) -
          ((1 / Real.pi * (|θ| * Real.log (1 / |θ|)) : ℝ) : ℂ)) := by
      rw [map_sub, map_sub, Complex.conj_ofReal, ← symb_neg]
      rw [show -|θ| = θ by rw [e]; ring]
      rw [map_div₀, map_one, map_ofNat]
    rw [e2, Complex.norm_conj]; exact key

lemma peelingTime_pos {P : ℝ} (hP : 1 < P) : 0 < F05.peelingTime P := by
  unfold F05.peelingTime
  have := Real.log_pos hP
  positivity

/-- `n (1/2 - symb(u/P)) → π T |u| / 2` in the Cauchy clock. -/
theorem LogTail.defect_scaled (h : LogTail w) {ι : Type*} {l : Filter ι} {P : ι → ℝ} {n : ι → ℕ}
    {T : ℝ} (hP : Tendsto P l atTop) (hn : Tendsto (fun i => duration (P i) (n i)) l (𝓝 T)) (u : ℝ) :
    Tendsto (fun i => (n i : ℂ) * (1 / 2 - symb w (u / P i))) l
      (𝓝 (((Real.pi * T / 2 : ℝ) : ℂ) * |u|)) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [zero_div, h.symb_zero, sub_self, mul_zero, abs_zero, Complex.ofReal_zero]
    exact tendsto_const_nhds
  have hu' : 0 < |u| := abs_pos.2 hu
  have hpi := Real.pi_pos
  let q : ι → ℝ := fun i => n i * (|u / P i| * Real.log (1 / |u / P i|))
  have hq : Tendsto q l (𝓝 (T * (Real.pi ^ 2 / 2) * |u|)) := by
    have h1 : Tendsto (fun i => 1 - Real.log |u| / Real.log (P i)) l (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ((Real.tendsto_log_atTop.comp hP).const_div_atTop _)
    have h2 := (hn.mul_const (Real.pi ^ 2 / 2 * |u|)).mul h1
    rw [sub_zero, mul_one, ← mul_assoc] at h2
    refine h2.congr' ?_
    filter_upwards [hP.eventually (eventually_gt_atTop 1)] with i hi
    have hi0 : 0 < P i := by linarith
    have hl := Real.log_pos hi
    simp only [q, duration, F05.peelingTime]
    rw [abs_div, abs_of_pos hi0, one_div_div, Real.log_div hi0.ne' hu'.ne']
    field_simp
  have hmain : Tendsto (fun i => ((1 / Real.pi * q i : ℝ) : ℂ)) l
      (𝓝 (((Real.pi * T / 2 : ℝ) : ℂ) * |u|)) := by
    have := (Complex.continuous_ofReal.tendsto _).comp (hq.const_mul (1 / Real.pi))
    have e : 1 / Real.pi * (T * (Real.pi ^ 2 / 2) * |u|) = Real.pi * T / 2 * |u| := by
      field_simp
    rw [e, Complex.ofReal_mul] at this
    exact this
  have hθ : Tendsto (fun i => |u / P i|) l (𝓝 0) := by
    simpa using (hP.const_div_atTop u).abs
  have herr : Tendsto (fun i => (n i : ℂ) * (1 / 2 - symb w (u / P i)) - ((1 / Real.pi * q i : ℝ) : ℂ))
      l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M := |T * (Real.pi ^ 2 / 2) * abs u| + 1
    have hM : 0 < M := by positivity
    obtain ⟨θ₀, h0, H⟩ := h.defect_norm (η := ε / (2 * M)) (by positivity)
    have hqM : ∀ᶠ i in l, |q i| < M := hq.abs.eventually (gt_mem_nhds (by simp [M]))
    filter_upwards [hP.eventually (eventually_gt_atTop 1), hqM, hθ.eventually (gt_mem_nhds h0)]
      with i hi hqi hti
    have hp : 0 < |u / P i| := abs_pos.2 (div_ne_zero hu (by linarith))
    have h3 := H (u / P i) hp hti.le
    rw [dist_zero_right]
    have e : (n i : ℂ) * (1 / 2 - symb w (u / P i)) - ((1 / Real.pi * q i : ℝ) : ℂ) =
        n i * ((1 / 2 - symb w (u / P i)) -
          ((1 / Real.pi * (|u / P i| * Real.log (1 / |u / P i|)) : ℝ) : ℂ)) := by
      simp only [q]; push_cast; ring
    rw [e, norm_mul, Complex.norm_natCast]
    calc _ ≤ (n i : ℝ) * (ε / (2 * M) * (|u / P i| * Real.log (1 / |u / P i|))) := by gcongr
      _ = ε / (2 * M) * q i := by simp only [q]; ring
      _ ≤ ε / (2 * M) * M := by gcongr; exact (le_abs_self _).trans hqi.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have := herr.add hmain
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- The rate dominates a square root, uniformly in the scale. -/
lemma sqrt_mul_log_le {P y : ℝ} (hP : 1 < P) (h1 : 1 ≤ y) (h2 : y ≤ Real.pi * P) :
    Real.sqrt y * Real.log P ≤ 4 * (y * (1 + Real.log (Real.pi * P / y))) := by
  have hy : 0 < y := by linarith
  have hP0 : 0 < P := by linarith
  have hl := Real.log_pos hP
  have hpi := Real.two_le_pi
  have hsy : Real.sqrt y ≤ y := by
    rw [Real.sqrt_le_left hy.le]; nlinarith
  have hsq := Real.mul_self_sqrt hy.le
  have h3 : 0 ≤ Real.log (Real.pi * P / y) := Real.log_nonneg (by rwa [le_div_iff₀ hy, one_mul])
  rcases le_total y (Real.sqrt P) with hc | hc
  · have h4 : Real.log P / 2 ≤ Real.log (Real.pi * P / y) := by
      rw [← Real.log_sqrt hP0.le]
      refine Real.log_le_log (Real.sqrt_pos.2 hP0) ?_
      rw [le_div_iff₀ hy]
      calc Real.sqrt P * y ≤ Real.sqrt P * Real.sqrt P := by gcongr
        _ = P := Real.mul_self_sqrt hP0.le
        _ ≤ Real.pi * P := by nlinarith
    calc _ ≤ y * Real.log P := by gcongr
      _ ≤ _ := by nlinarith
  · have h5 : Real.log P ≤ 4 * Real.sqrt y := by
      have e : Real.log P = 4 * Real.log (Real.sqrt (Real.sqrt P)) := by
        rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hP0.le]; ring
      have h6 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 hP0))
      have h7 := Real.sqrt_le_sqrt hc
      rw [e]; linarith
    calc _ ≤ Real.sqrt y * (4 * Real.sqrt y) := by gcongr
      _ = 4 * y := by linear_combination 4 * hsq
      _ ≤ _ := by nlinarith

/-- The common integrable majorant. -/
def major (c : ℝ) (u : ℝ) : ℝ := Real.exp c * Real.exp (-(c * Real.sqrt |u|))

lemma major_nonneg (c u : ℝ) : 0 ≤ major c u := by unfold major; positivity

lemma integrable_major {c : ℝ} (hc : 0 < c) : Integrable (major c) := by
  unfold major
  refine Integrable.const_mul ?_ _
  refine (integrable_inv_one_add_sq.const_mul (1 + 24 / c ^ 4)).mono'
    (by fun_prop) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  have h1 := Real.pow_div_factorial_le_exp (x := c * Real.sqrt |u|) (by positivity) 4
  have h2 := Real.add_one_le_exp (c * Real.sqrt |u|)
  have h3 : (c * Real.sqrt |u|) ^ 4 = c ^ 4 * u ^ 2 := by
    rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul (Real.sqrt |u|), Real.sq_sqrt (abs_nonneg _), sq_abs]
  rw [h3] at h1
  norm_num [Nat.factorial] at h1
  have h4 : u ^ 2 ≤ Real.exp (c * Real.sqrt |u|) * (24 / c ^ 4) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
  have h5 : 0 ≤ c * Real.sqrt |u| := by positivity
  nlinarith

lemma exp_rate_le_major {c a P : ℝ} (hc : 0 < c) (ha : 0 < a) (hP : 1 < P) {n : ℕ}
    (hn : a ≤ duration P n) {u : ℝ} (hu : |u / P| ≤ Real.pi) :
    Real.exp (-(c * n * rate (u / P))) ≤ major (c * a) u := by
  have hP0 : 0 < P := by linarith
  have hl := Real.log_pos hP
  have hr := rate_nonneg hu
  unfold major
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hca : 0 < c * a := by positivity
  rcases le_total |u| 1 with h1 | h1
  · have : Real.sqrt |u| ≤ 1 := by rw [Real.sqrt_le_one]; exact h1
    have h2 : 0 ≤ c * n * rate (u / P) := by positivity
    nlinarith
  · have hu0 : 0 < |u| := by linarith
    have h2 : |u| ≤ Real.pi * P := by
      rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0] at hu; exact hu
    have h3 := sqrt_mul_log_le hP h1 h2
    have h4 : a * (Real.pi ^ 2 / 2 * P / Real.log P) ≤ n := by
      unfold duration at hn
      rwa [le_div_iff₀ (peelingTime_pos hP)] at hn
    have e : rate (u / P) = |u| * (1 + Real.log (Real.pi * P / |u|)) / P := by
      unfold rate
      rw [abs_div, abs_of_pos hP0, div_div_eq_mul_div]; ring
    have h5 : Real.sqrt |u| ≤ n * rate (u / P) / a := by
      rw [le_div_iff₀ ha]
      have hw : 0 ≤ |u| * (1 + Real.log (Real.pi * P / |u|)) := by
        have := (mul_nonneg (Real.sqrt_nonneg |u|) hl.le).trans h3; linarith
      calc Real.sqrt |u| * a = Real.sqrt |u| * Real.log P * (a / Real.log P) := by field_simp
        _ ≤ 4 * (|u| * (1 + Real.log (Real.pi * P / |u|))) * (a / Real.log P) := by gcongr
        _ ≤ Real.pi ^ 2 / 2 * (|u| * (1 + Real.log (Real.pi * P / |u|))) * (a / Real.log P) := by
            gcongr; nlinarith [Real.pi_gt_three]
        _ = a * (Real.pi ^ 2 / 2 * P / Real.log P) *
              (|u| * (1 + Real.log (Real.pi * P / |u|)) / P) := by field_simp
        _ ≤ n * (|u| * (1 + Real.log (Real.pi * P / |u|)) / P) := by gcongr
        _ = n * rate (u / P) := by rw [e]
    have h7 : c * a * Real.sqrt |u| ≤ c * n * rate (u / P) := by
      calc _ ≤ c * a * (n * rate (u / P) / a) := by gcongr
        _ = _ := by field_simp
    linarith

end CriticalFK.P33
