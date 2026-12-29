import CriticalFK.P25DiscKoebe
import CriticalFK.P25DiscMean

/-! P25: the logarithm of the hyperbolic derivative against a Poisson integral. -/
noncomputable section
open Set Filter Topology Metric Complex Real MeasureTheory
namespace CriticalFK.P25.Disc
variable {ψ : ℂ → ℂ}

theorem quot_aux {u v p q : ℂ} (hv : v ≠ 0) (hp : p ≠ 0) : u / q = u / v * p / q * (v / p) := by
  rw [div_mul_div_comm, mul_right_comm, div_mul_cancel₀ _ hv, mul_div_mul_right _ _ hp]

theorem neg_log_hyp_le (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1))
    (hm : MapsTo ψ (ball 0 1) (ball 0 1)) {x : ℂ} {r κ : ℝ} (hxr : ‖x‖ < r) (hr : r < 1)
    (hκ : 0 < κ) (hs : ∀ w : ℂ, ‖w‖ = r → κ ≤ ‖quo (ψ x) (ψ w)‖) :
    -Real.log (hyp ψ x) ≤ pois r (fun w => (1 - ‖quo (ψ x) (ψ w)‖ ^ 2) / (2 * κ ^ 2)) x := by
  have hr0 : 0 < r := (norm_nonneg x).trans_lt hxr
  have hx : ‖x‖ < 1 := hxr.trans hr
  have hxb : x ∈ ball (0 : ℂ) 1 := by simpa using hx
  have ha : ‖ψ x‖ < 1 := by simpa using hm hxb
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  have hdx : deriv ψ x ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi hxb
  have hψ1 : ∀ w ∈ ball (0 : ℂ) 1, ‖ψ w‖ < 1 := fun w hw => by simpa using hm hw
  set g : ℂ → ℂ := fun w => dslope ψ x w * (1 - (starRingEnd ℂ) x * w) /
    (1 - (starRingEnd ℂ) (ψ x) * ψ w) with hg
  have hds : DifferentiableOn ℂ (dslope ψ x) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hxb)).2 hd
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    refine (hds.mul (by fun_prop)).div (by fun_prop) fun w hw => ?_
    exact den_ne ha (hψ1 w hw).le
  have hg0 : ∀ w ∈ ball (0 : ℂ) 1, g w ≠ 0 := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by simpa using hw
    refine div_ne_zero (mul_ne_zero ?_ (den_ne hx hw1.le)) (den_ne ha (hψ1 w hw).le)
    by_cases h : w = x
    · rw [h, dslope_same]; exact hdx
    · rw [dslope_of_ne _ h, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun e => h (hi hw hxb e)) (sub_ne_zero.2 h)
  have hH : InnerProductSpace.HarmonicOnNhd (fun w => Real.log ‖g w‖) (closedBall 0 r) :=
    fun w hw => (hgd.analyticAt (isOpen_ball.mem_nhds (hsub hw))).harmonicAt_log_norm
      (hg0 w (hsub hw))
  have hP := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul (w := x) hH
    (by simpa using hxr)
  have hgx : ‖g x‖ = hyp ψ x := by
    simp only [hg, dslope_same, norm_div, norm_mul, norm_one_sub hx, norm_one_sub ha, hyp]
  have hP' : pois r (fun w => Real.log ‖g w‖) x = Real.log (hyp ψ x) := by
    rw [← hgx]; exact hP
  have hsph : ∀ w ∈ sphere (0 : ℂ) |r|, ‖w‖ = r := fun w hw => by
    rwa [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hw
  have hsb : sphere (0 : ℂ) |r| ⊆ ball 0 1 := fun w hw => by
    rw [mem_ball_zero_iff, hsph w hw]; exact hr
  have hc1 : ContinuousOn (fun w => Real.log ‖g w‖) (sphere 0 |r|) :=
    ((hgd.continuousOn.mono hsb).norm).log fun w hw => norm_ne_zero_iff.2 (hg0 w (hsb hw))
  have hc2 : ContinuousOn (fun w => (1 - ‖quo (ψ x) (ψ w)‖ ^ 2) / (2 * κ ^ 2)) (sphere 0 |r|) := by
    have : ContinuousOn (fun w => quo (ψ x) (ψ w)) (sphere 0 |r|) := by
      have h1 : ContinuousOn ψ (sphere 0 |r|) := hd.continuousOn.mono hsb
      exact (h1.sub continuousOn_const).div (continuousOn_const.sub (continuousOn_const.mul h1))
        fun w hw => den_ne ha (hψ1 w (hsb hw)).le
    fun_prop
  have hneg : -Real.log (hyp ψ x) = pois r (fun w => (-1) * Real.log ‖g w‖) x := by
    rw [pois_mul, hP']; ring
  rw [hneg]
  refine pois_mono hxr (continuousOn_const.mul hc1) hc2 fun w hw => ?_
  have hwr := hsph w hw
  have hwb := hsb hw
  have hw1 : ‖w‖ < 1 := by rw [hwr]; exact hr
  have hwx : w ≠ x := by rintro rfl; exact absurd hwr hxr.ne
  have hq1 : ‖quo x w‖ < 1 := quo_norm_lt hx hw1
  have hq2 : ‖quo (ψ x) (ψ w)‖ < 1 := quo_norm_lt ha (hψ1 w hwb)
  have hk := hs w hwr
  have hq0 : 0 < ‖quo x w‖ := by
    rw [norm_pos_iff, quo]
    exact div_ne_zero (sub_ne_zero.2 hwx) (den_ne hx hw1.le)
  have hge : ‖quo (ψ x) (ψ w)‖ ≤ ‖g w‖ := by
    have e : quo (ψ x) (ψ w) = g w * quo x w := by
      have h1 : w - x ≠ 0 := sub_ne_zero.2 hwx
      have h2 := den_ne hx hw1.le
      have h3 := den_ne ha (hψ1 w hwb).le
      simp only [hg, dslope_of_ne _ hwx, slope_def_field, quo]
      exact quot_aux h1 h2
    rw [e, norm_mul]
    nlinarith [norm_nonneg (g w)]
  have h1 := Real.log_le_log (hκ.trans_le hk) hge
  rcases neg_log_le hκ hk with h2 | h2
  · linarith
  · linarith

end CriticalFK.P25.Disc
