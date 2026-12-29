import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-! Averages over circles of a fixed radius of functions with a cubic logarithmic growth at finitely many
points are bounded, uniformly in the centre, also for circles which come close to these points. -/

noncomputable section
open MeasureTheory Set Filter Topology Metric Real
namespace CriticalFK.P240

/-- `|sin|^(-1/2)` is integrable over every interval. -/
theorem sin_rpow_integrable (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => |sin θ| ^ (-(1 / 2) : ℝ)) volume a b := by
  have hm : Measurable (fun θ : ℝ => |sin θ| ^ (-(1 / 2) : ℝ)) := by fun_prop
  have h1 : IntervalIntegrable (fun θ : ℝ => |sin θ| ^ (-(1 / 2) : ℝ)) volume 0 (π / 2) := by
    have h0 : IntervalIntegrable (fun θ : ℝ => (2 / π) ^ (-(1 / 2) : ℝ) * θ ^ (-(1 / 2) : ℝ))
        volume 0 (π / 2) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    refine h0.mono_fun hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun θ hθ => ?_)
    rw [uIoc_of_le (by positivity)] at hθ
    have hp : (0 : ℝ) < 2 / π := by positivity
    have hs : 2 / π * θ ≤ |sin θ| := by
      have := mul_abs_le_abs_sin (x := θ) (by rw [abs_of_pos hθ.1]; exact hθ.2)
      rwa [abs_of_pos hθ.1] at this
    have hpos : 0 < 2 / π * θ := mul_pos hp hθ.1
    dsimp only
    rw [← mul_rpow hp.le hθ.1.le, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact rpow_le_rpow_of_nonpos hpos hs (by norm_num)
  have h2 : IntervalIntegrable (fun θ : ℝ => |sin θ| ^ (-(1 / 2) : ℝ)) volume (-(π / 2)) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (f := fun θ : ℝ => |sin θ| ^ (-(1 / 2) : ℝ))).1 h1
    simpa only [sin_neg, abs_neg, neg_zero] using h.symm
  have hper : Function.Periodic (fun θ : ℝ => |sin θ| ^ (-(1 / 2) : ℝ)) π := by
    intro θ
    simp only [sin_add_pi, abs_neg]
  refine hper.intervalIntegrable pi_ne_zero (t := -(π / 2)) ?_ a b
  have h3 := h2.trans h1
  rwa [show -(π / 2) + π = π / 2 by ring]

/-- The angular bound: the distance of a point of a circle to any point is at least `r |sin|`. -/
theorem circle_dist_ge (z p : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    r * |sin (θ - (p - z).arg)| ≤ ‖circleMap z r θ - p‖ := by
  set v := p - z with hv
  set α := v.arg with hα
  have h1 : circleMap z r θ - p = (r * Complex.exp ((θ - α : ℝ) * Complex.I) - ‖v‖) *
      Complex.exp (α * Complex.I) := by
    have h2 : (‖v‖ : ℂ) * Complex.exp (α * Complex.I) = v := Complex.norm_mul_exp_arg_mul_I v
    have h3 : Complex.exp ((θ - α : ℝ) * Complex.I) * Complex.exp (α * Complex.I) =
        Complex.exp (θ * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [sub_mul, h2, mul_assoc, h3, circleMap, hv]
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, abs_mul, abs_of_nonneg hr]

/-- The average of `|x - p|^(-1/2)` over the circles of radius `r`. -/
theorem average_rpow_le {r : ℝ} (hr : 0 < r) : ∃ M : ℝ, ∀ z p : ℂ, (∀ x ∈ sphere z r, x ≠ p) →
    Real.circleAverage (fun x : ℂ => ‖x - p‖ ^ (-(1 / 2) : ℝ)) z r ≤ M := by
  refine ⟨(2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, r ^ (-(1 / 2) : ℝ) * |sin θ| ^ (-(1 / 2) : ℝ),
    fun z p hz => ?_⟩
  set α := (p - z).arg
  have hs : ∀ θ, circleMap z r θ ∈ sphere z r := fun θ => circleMap_mem_sphere z hr.le θ
  have hc : Continuous fun θ : ℝ => ‖circleMap z r θ - p‖ ^ (-(1 / 2) : ℝ) :=
    ((continuous_circleMap z r).sub continuous_const).norm.rpow_const
      fun θ => Or.inl (norm_ne_zero_iff.2 (sub_ne_zero.2 (hz _ (hs θ))))
  have hi : IntervalIntegrable (fun θ : ℝ => r ^ (-(1 / 2) : ℝ) * |sin (θ - α)| ^ (-(1 / 2) : ℝ))
      volume 0 (2 * π) := by
    have h := (sin_rpow_integrable (0 - α) (2 * π - α)).comp_sub_right α
    simp only [sub_add_cancel] at h
    exact h.const_mul _
  have hper : Function.Periodic (fun θ : ℝ => r ^ (-(1 / 2) : ℝ) * |sin θ| ^ (-(1 / 2) : ℝ))
      (2 * π) := by
    intro θ
    simp only [sin_add_two_pi]
  have he : ∫ θ in (0 : ℝ)..2 * π, r ^ (-(1 / 2) : ℝ) * |sin (θ - α)| ^ (-(1 / 2) : ℝ) =
      ∫ θ in (0 : ℝ)..2 * π, r ^ (-(1 / 2) : ℝ) * |sin θ| ^ (-(1 / 2) : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_right
      (fun θ : ℝ => r ^ (-(1 / 2) : ℝ) * |sin θ| ^ (-(1 / 2) : ℝ)) α]
    have h := hper.intervalIntegral_add_eq (0 - α) 0
    rwa [zero_add, show 0 - α + 2 * π = 2 * π - α by ring] at h
  rw [Real.circleAverage_def, smul_eq_mul, ← he]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_ae (by positivity) (hc.intervalIntegrable _ _) hi ?_
  have hz0 : ∀ᵐ θ : ℝ, sin (θ - α) ≠ 0 := by
    have hcount : ({θ : ℝ | sin (θ - α) = 0}).Countable := by
      refine (countable_range fun n : ℤ => (n : ℝ) * π + α).mono fun θ hθ => ?_
      obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hθ
      exact ⟨n, by simp only [hn]; ring⟩
    exact measure_eq_zero_iff_ae_notMem.1 (hcount.measure_zero volume)
  filter_upwards [hz0] with θ hθ
  have hp : 0 < |sin (θ - α)| := abs_pos.2 hθ
  rw [← mul_rpow hr.le hp.le]
  exact rpow_le_rpow_of_nonpos (mul_pos hr hp) (circle_dist_ge z p hr.le θ) (by norm_num)

/-- The logarithmic weight of an affine function. -/
def logWeight (a b : ℂ) (x : ℂ) : ℝ := (1 + |log ‖a * x + b‖|) ^ 3

theorem logWeight_nonneg (a b x : ℂ) : 0 ≤ logWeight a b x := by unfold logWeight; positivity

theorem cube_le_rpow {t : ℝ} (ht : 0 < t) :
    (1 + |log t|) ^ 3 ≤ 216 * (1 + t + t ^ (-(1 / 2) : ℝ)) := by
  have h1 : 1 + |log t| ≤ 6 * exp (|log t| / 6) := by
    linarith [add_one_le_exp (|log t| / 6), abs_nonneg (log t)]
  have h2 : exp (|log t| / 6) ^ 3 = exp (|log t| / 2) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have h3 : exp (|log t| / 2) ≤ 1 + t + t ^ (-(1 / 2) : ℝ) := by
    have h4 : 0 ≤ t ^ (-(1 / 2) : ℝ) := by positivity
    rcases abs_cases (log t) with ⟨h, h'⟩ | ⟨h, -⟩ <;> rw [h]
    · have : exp (log t / 2) ≤ exp (log t) := exp_le_exp.2 (by linarith)
      rw [exp_log ht] at this
      linarith
    · have : exp (-log t / 2) = t ^ (-(1 / 2) : ℝ) := by
        rw [rpow_def_of_pos ht]; congr 1; ring
      rw [this]
      linarith
  calc (1 + |log t|) ^ 3 ≤ (6 * exp (|log t| / 6)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    _ = 216 * exp (|log t| / 2) := by rw [mul_pow, h2]; norm_num
    _ ≤ _ := by gcongr

theorem logWeight_continuousOn (a b : ℂ) : ContinuousOn (logWeight a b) {x | a * x + b ≠ 0} := by
  unfold logWeight
  have h : ContinuousOn (fun x : ℂ => log ‖a * x + b‖) {x | a * x + b ≠ 0} :=
    (by fun_prop : Continuous fun x : ℂ => ‖a * x + b‖).continuousOn.log
      fun x hx => norm_ne_zero_iff.2 hx
  exact (continuousOn_const.add h.abs).pow 3

/-- Circle averages of the weight, uniformly for centres in a ball. -/
theorem logWeight_average {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, ∀ z ∈ closedBall z₀ 1, (∀ x ∈ sphere z r, a * x + b ≠ 0) →
      Real.circleAverage (logWeight a b) z r ≤ M := by
  by_cases ha : a = 0
  · subst a
    refine ⟨(1 + |log ‖b‖|) ^ 3, fun z _ _ => le_of_eq ?_⟩
    have : logWeight 0 b = fun _ => (1 + |log ‖b‖|) ^ 3 := by
      funext x; simp [logWeight]
    rw [this, Real.circleAverage_const]
  obtain ⟨M, hM⟩ := average_rpow_le hr
  let B := ‖a‖ * (‖z₀‖ + 1 + r) + ‖b‖
  refine ⟨216 * (1 + B) + 216 * ‖a‖ ^ (-(1 / 2) : ℝ) * M, fun z hz hx => ?_⟩
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hfac : ∀ x : ℂ, a * x + b = a * (x - (-b / a)) := by intro x; field_simp; ring
  have hne : ∀ x ∈ sphere z r, x ≠ -b / a := by
    intro x hxs he
    exact hx x hxs (by rw [hfac, he, sub_self, mul_zero])
  have hci1 : CircleIntegrable (logWeight a b) z r :=
    ((logWeight_continuousOn a b).mono fun x hxs => hx x hxs).circleIntegrable hr.le
  have hpc : CircleIntegrable (fun x : ℂ => ‖x - (-b / a)‖ ^ (-(1 / 2) : ℝ)) z r := by
    refine ContinuousOn.circleIntegrable hr.le ?_
    exact (by fun_prop : Continuous fun x : ℂ => ‖x - (-b / a)‖).continuousOn.rpow_const
      fun x hxs => Or.inl (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne x hxs)))
  have hc0 : CircleIntegrable (fun _ : ℂ => 216 * (1 + B)) z r := circleIntegrable_const _ _ _
  have hc1 : CircleIntegrable (fun x : ℂ => (216 * ‖a‖ ^ (-(1 / 2) : ℝ)) •
      ‖x - (-b / a)‖ ^ (-(1 / 2) : ℝ)) z r := hpc.const_smul
  have hle : ∀ x ∈ sphere z |r|, logWeight a b x ≤ 216 * (1 + B) +
      (216 * ‖a‖ ^ (-(1 / 2) : ℝ)) • ‖x - (-b / a)‖ ^ (-(1 / 2) : ℝ) := by
    rw [abs_of_pos hr]
    intro x hxs
    have hn : ‖x‖ ≤ ‖z₀‖ + 1 + r := by
      have h1 : ‖x - z‖ = r := by simpa [dist_eq_norm] using hxs
      have h2 : ‖z - z₀‖ ≤ 1 := by simpa [dist_eq_norm] using hz
      calc ‖x‖ = ‖z₀ + (z - z₀) + (x - z)‖ := by congr 1; ring
        _ ≤ ‖z₀‖ + ‖z - z₀‖ + ‖x - z‖ := norm_add₃_le
        _ ≤ _ := by rw [h1]; linarith
    have hB : ‖a * x + b‖ ≤ B := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hn hap.le) le_rfl
    have hpos : 0 < ‖a * x + b‖ := norm_pos_iff.2 (hx x hxs)
    refine (cube_le_rpow hpos).trans ?_
    have hsplit : ‖a * x + b‖ ^ (-(1 / 2) : ℝ) =
        ‖a‖ ^ (-(1 / 2) : ℝ) * ‖x - (-b / a)‖ ^ (-(1 / 2) : ℝ) := by
      rw [hfac, norm_mul, mul_rpow (norm_nonneg _) (norm_nonneg _)]
    rw [hsplit, smul_eq_mul]
    nlinarith
  refine (Real.circleAverage_mono hci1 (hc0.add hc1) hle).trans ?_
  have hadd := Real.circleAverage_fun_add hc0 hc1
  change Real.circleAverage (fun x : ℂ => 216 * (1 + B) + (216 * ‖a‖ ^ (-(1 / 2) : ℝ)) •
    ‖x - (-b / a)‖ ^ (-(1 / 2) : ℝ)) z r ≤ _
  rw [hadd, Real.circleAverage_const, Real.circleAverage_fun_smul, smul_eq_mul]
  have := hM z (-b / a) hne
  gcongr

/-- A function with a cubic logarithmic growth at the zeros of two affine functions has bounded circle
averages, over the circles which avoid these zeros. -/
theorem average_bound {a b c d : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0) (z₀ : ℂ) {r : ℝ}
    (hr : 0 < r) {β : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ContinuousOn β {x | c * x + d ≠ 0 ∧ a * x + b ≠ 0})
    (hβ : ∀ x, c * x + d ≠ 0 → a * x + b ≠ 0 → |β x| ≤ C * (logWeight a b x + logWeight c d x)) :
    ∃ M : ℝ, ∀ z ∈ closedBall z₀ 1, (∀ x ∈ sphere z r, c * x + d ≠ 0) →
      (∀ x ∈ sphere z r, a * x + b ≠ 0) → |Real.circleAverage β z r| ≤ M := by
  obtain ⟨M₁, h₁⟩ := logWeight_average hab z₀ hr
  obtain ⟨M₂, h₂⟩ := logWeight_average hcd z₀ hr
  refine ⟨C * (M₁ + M₂), fun z hz hd hn => ?_⟩
  have i1 : CircleIntegrable (logWeight a b) z r :=
    ((logWeight_continuousOn a b).mono fun x hxs => hn x hxs).circleIntegrable hr.le
  have i2 : CircleIntegrable (logWeight c d) z r :=
    ((logWeight_continuousOn c d).mono fun x hxs => hd x hxs).circleIntegrable hr.le
  have i3 : CircleIntegrable (fun x => |β x|) z r :=
    ((hc.mono fun x hxs => ⟨hd x hxs, hn x hxs⟩).abs).circleIntegrable hr.le
  refine Real.abs_circleAverage_le_circleAverage_abs.trans ?_
  have i4 : CircleIntegrable (fun x => logWeight a b x + logWeight c d x) z r := i1.add i2
  have hle := Real.circleAverage_mono (f₁ := fun x => |β x|)
    (f₂ := fun x => C • (logWeight a b x + logWeight c d x)) i3 (i4.const_smul)
    (by rw [abs_of_pos hr]; exact fun x hxs => hβ x (hd x hxs) (hn x hxs))
  refine hle.trans ?_
  rw [Real.circleAverage_fun_smul, Real.circleAverage_fun_add i1 i2, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (h₁ z hz hn) (h₂ z hz hd)) hC

end CriticalFK.P240
