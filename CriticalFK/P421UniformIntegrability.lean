import CriticalFK.P421Moment
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal Classical
namespace CriticalFK.P421

lemma power_tail_bound {x L θ α : ℝ} (hL : 1 ≤ L) (hx : L < x)
    (hθ : 0 ≤ θ) (hα : θ < α) :
    1+x^θ ≤ 2*L^(θ-α)*(1+x^α) := by
  have hLp : 0 < L := by linarith
  have hxp : 0 < x := hLp.trans hx
  have h1 : 1 ≤ x^θ := Real.one_le_rpow (by linarith) hθ
  have he : x^θ = x^(θ-α)*x^α := by rw [← Real.rpow_add hxp]; congr 1; ring
  have hpow : x^(θ-α) ≤ L^(θ-α) :=
    Real.rpow_le_rpow_of_nonpos hLp hx.le (by linarith)
  have hm := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hxp.le α)
  rw [← he] at hm
  nlinarith [Real.rpow_pos_of_pos hLp (θ-α)]

/-- A larger moment permits reverse Fatou when domination is only eventual
at each sample, with no common index of domination. -/
theorem eventually_lintegral_le_of_larger_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℝ≥0∞} {M : ℕ → Ω → ℝ} {g : Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hM : ∀ n, Measurable (M n)) (hg : Measurable g)
    (h0 : ∀ n ω, 0 ≤ M n ω) {θ α K : ℝ} (hθ : 0 ≤ θ) (hα : θ < α)
    (hK : 0 < K)
    (hbound : ∀ n ω, f n ω ≤ ENNReal.ofReal (1+(M n ω)^θ))
    (hmoment : ∀ n, ∫⁻ ω, ENNReal.ofReal (1+(M n ω)^α) ∂μ ≤ ENNReal.ofReal K)
    (hevent : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, f n ω ≤ g ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∫⁻ ω, f n ω ∂μ ≤ (∫⁻ ω, g ω ∂μ) + ENNReal.ofReal ε := by
  have hlim : Tendsto (fun L : ℝ => 2*L^(θ-α)*K) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by linarith : 0 < α-θ)).const_mul 2 |>.mul_const K
    simpa only [neg_sub, mul_zero, zero_mul] using this
  obtain ⟨L, hL, hsmall⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually_lt_const (half_pos hε))).exists
  let B (n : ℕ) : Set Ω := {ω | g ω < f n ω}
  have hB n : MeasurableSet (B n) := measurableSet_lt hg (hf n)
  have hzero : Tendsto (fun n => μ (B n)) atTop (𝓝 0) := by
    have H := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun n => (B n).indicator (fun _ => (1 : ℝ≥0∞)))
      (f := fun _ => 0) (fun _ => 1)
      (fun n => measurable_const.indicator (hB n))
      (fun n => .of_forall fun ω => by simp only [indicator_apply]; split_ifs <;> simp)
      (by simp) ?_
    · simpa only [lintegral_indicator_const (hB _), one_mul, lintegral_zero] using H
    filter_upwards [hevent] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    simp [B, not_lt.mpr hn]
  have hsmallprob : ∀ᶠ n in atTop,
      ENNReal.ofReal (1+L^θ) * μ (B n) < ENNReal.ofReal (ε/2) := by
    have H : Tendsto (fun n => ENNReal.ofReal (1+L^θ)*μ (B n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hzero
        (a := ENNReal.ofReal (1+L^θ)) (Or.inr ENNReal.ofReal_ne_top)
    exact H.eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hε))
  filter_upwards [hsmallprob] with n hn
  calc
    _ ≤ ∫⁻ ω, (g ω + ENNReal.ofReal (1+L^θ) * (B n).indicator (fun _ => 1) ω +
        ENNReal.ofReal (2*L^(θ-α)) * ENNReal.ofReal (1+(M n ω)^α)) ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      by_cases hBω : ω ∈ B n
      · rw [indicator_of_mem hBω, mul_one]
        by_cases hML : M n ω ≤ L
        · refine (hbound n ω).trans ((le_add_left ?_).trans le_self_add)
          exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl
            (Real.rpow_le_rpow (h0 n ω) hML hθ))
        · refine (hbound n ω).trans (le_add_left ?_)
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (power_tail_bound hL (lt_of_not_ge hML) hθ hα)
      · rw [indicator_of_notMem hBω, mul_zero, add_zero]
        exact (le_of_not_gt hBω).trans le_self_add
    _ = (∫⁻ ω, g ω ∂μ) + ENNReal.ofReal (1+L^θ)*μ (B n) +
        ENNReal.ofReal (2*L^(θ-α))*(∫⁻ ω, ENNReal.ofReal (1+(M n ω)^α) ∂μ) := by
      rw [lintegral_add_left (f := fun ω => g ω + ENNReal.ofReal (1+L^θ) *
        (B n).indicator (fun _ => 1) ω)
        (hg.add (measurable_const.mul (measurable_const.indicator (hB n)))), lintegral_add_left hg,
        lintegral_const_mul _ (measurable_const.indicator (hB n)),
        lintegral_indicator_const (hB n), one_mul,
        lintegral_const_mul _ (show Measurable (fun ω => ENNReal.ofReal (1+(M n ω)^α)) from
          (measurable_const.add ((hM n).pow_const α)).ennreal_ofReal)]
    _ ≤ (∫⁻ ω, g ω ∂μ) + ENNReal.ofReal (ε/2) +
        ENNReal.ofReal (2*L^(θ-α)*K) := by
      rw [ENNReal.ofReal_mul (p := 2*L^(θ-α)) (by positivity)]
      exact add_le_add (add_le_add le_rfl hn.le)
        (mul_le_mul le_rfl (hmoment n) zero_le zero_le)
    _ ≤ (∫⁻ ω, g ω ∂μ) + ENNReal.ofReal ε := by
      rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))

end CriticalFK.P421
