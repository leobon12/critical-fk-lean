import CriticalFK.P205Vanish
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! P1133: a bounded function, harmonic in the disk near the point 1, whose
sleeve averages vanish on a small arc around 1, tends to zero at 1.
The error of a localized Poisson integral is controlled by the barrier
`1 - re w`. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric InnerProductSpace IGBlueprint CriticalFK.S10
open scoped ContDiff
namespace CriticalFK.P1133
open P205

/-- The barrier is at least one on the inner boundary of the lens. -/
theorem barrier_ge {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖w - 1‖ ^ 2 ≤ 2 * (1 - w.re) := by
  have h1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1 ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  nlinarith

theorem re_harmonic (c : ℝ) (w : ℂ) : HarmonicAt (fun w : ℂ => c * (1 - w.re)) w := by
  have h : HarmonicAt (fun w : ℂ => (1 - w).re) w :=
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun w : ℂ => 1 - w) w).harmonicAt_re
  have h2 := h.const_smul (c := c)
  refine (harmonicAt_congr_nhds (Eventually.of_forall fun x => ?_)).1 h2
  simp

/-- Comparison with the Poisson integral of data which agree only near 1. -/
theorem lens_bound {r K : ℝ} (hr : 0 < r) {G D : ℂ → ℝ}
    (hG : HarmonicOnNhd G (closedBall 0 1 ∩ closedBall 1 r))
    (hK : ∀ w, |G w| ≤ K) (hD : Data D) (hDK : ∀ w ∈ sphere (0:ℂ) 1, |D w| ≤ K)
    (hDG : ∀ w ∈ sphere (0:ℂ) 1, w ∈ closedBall (1:ℂ) r → D w = G w)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (hz' : z ∈ ball (1:ℂ) r) :
    |G z - pois D z| ≤ 4 * K / r ^ 2 * (1 - z.re) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hr2 : 0 < r ^ 2 := by positivity
  set O : Set ℂ := ball 0 1 ∩ ball 1 r with hO
  have hOo : IsOpen O := isOpen_ball.inter isOpen_ball
  have hOc : closure O ⊆ closedBall 0 1 ∩ closedBall 1 r :=
    closure_minimal (inter_subset_inter ball_subset_closedBall ball_subset_closedBall)
      (isClosed_closedBall.inter isClosed_closedBall)
  set c := 4 * K / r ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hbar : Continuous fun w : ℂ => c * (1 - w.re) := by fun_prop
  have key : ∀ σ : ℝ, |σ| = 1 → σ * (G z - pois D z) ≤ c * (1 - z.re) := by
    intro σ hσ
    have h2 := harmonic_le_zero_of_frontier hOo (isBounded_ball.subset inter_subset_left)
      (f := fun w => σ * (G w - pois D w) - c * (1 - w.re)) ?_ ?_ z ⟨hz, hz'⟩
    · linarith
    · intro w hw
      exact (((hG w ⟨ball_subset_closedBall hw.1, ball_subset_closedBall hw.2⟩).sub
        (pois_harmonic hD w hw.1)).const_smul (c := σ)).sub (re_harmonic c w)
    · intro ζ hζ hζ' e he
      have h3 := hOc hζ
      have h3n : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.1 h3.1
      have hb : Tendsto (fun w : ℂ => c * (1 - w.re)) (𝓝[O] ζ) (𝓝 (c * (1 - ζ.re))) :=
        (hbar.tendsto ζ).mono_left nhdsWithin_le_nhds
      have hbr := barrier_ge h3n
      rcases lt_or_eq_of_le h3n with h4 | h4
      · have h5 : ‖ζ - 1‖ = r := by
          refine le_antisymm (mem_closedBall_iff_norm.1 h3.2) (not_lt.1 fun h => hζ' ?_)
          exact ⟨mem_ball_zero_iff.2 h4, mem_ball_iff_norm.2 h⟩
        rw [h5] at hbr
        have h6 : 2 * K ≤ c * (1 - ζ.re) := by
          have : c * (r ^ 2 / 2) = 2 * K := by rw [hc]; field_simp; ring
          rw [← this]
          exact mul_le_mul_of_nonneg_left (by linarith) hc0
        filter_upwards [hb.eventually_const_lt (show c * (1 - ζ.re) - e < _ by linarith),
          self_mem_nhdsWithin] with w hw hwO
        have h7 : |σ * (G w - pois D w)| ≤ 2 * K := by
          rw [abs_mul, hσ, one_mul]
          have := abs_sub (G w) (pois D w)
          have := hK w
          have := pois_bound hD hDK hwO.1
          linarith
        have := le_abs_self (σ * (G w - pois D w))
        linarith
      · have hζs : ζ ∈ sphere (0:ℂ) 1 := mem_sphere_zero_iff_norm.2 h4
        have h5 : Tendsto G (𝓝[O] ζ) (𝓝 (G ζ)) :=
          (hG ζ h3).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h6 := (pois_tendsto hD hζs).mono_left (nhdsWithin_mono _ (inter_subset_left : O ⊆ _))
        rw [hDG ζ hζs h3.2] at h6
        have h7 := ((h5.sub h6).const_mul σ).sub hb
        rw [sub_self, mul_zero, zero_sub] at h7
        refine h7.eventually_lt_const ?_
        have : 0 ≤ c * (1 - ζ.re) := mul_nonneg hc0 (by nlinarith [sq_nonneg ‖ζ - 1‖])
        linarith
  rw [abs_le]
  constructor
  · have := key (-1) (by simp); linarith
  · have := key 1 (by simp); linarith

/-- A Poisson integral of data near 1 is a single angular test. -/
theorem pois_local {χ H : ℂ → ℝ} (hχ : ∀ ζ : ℂ, 1 ≤ ‖ζ - 1‖ → χ ζ = 0)
    (hD : Data fun ζ => χ ζ * H ζ) {z : ℂ} (hz : ‖z‖ < 1) :
    pois (fun ζ => χ ζ * H ζ) z =
      (2 * Real.pi)⁻¹ * ∫ t, half1 z t * χ (cis t) * H (cis t) := by
  have h2 : ∀ t, half2 z t * (χ (-cis t) * H (-cis t)) = 0 := by
    intro t
    by_cases h : 1 ≤ ‖-cis t - 1‖
    · rw [hχ _ h, zero_mul, mul_zero]
    · have h3 : ‖-cis t - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (-cis t - 1), not_le.1 h]
      have h4 : ‖cis t‖ ^ 2 = 1 := by rw [cis_norm, one_pow]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h3 h4
      simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
        Complex.one_im] at h3
      have h5 : sharp t = 0 := by
        unfold sharp
        split_ifs
        · exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
        · rfl
      rw [half2, h5, zero_mul, zero_mul]
  rw [pois_split hD hz]
  simp only [h2, integral_zero, add_zero, mul_assoc]

/-- **Local vanishing, with a rate.** -/
theorem local_vanish {r r' R K : ℝ} (hr : 0 < r) (hrr : r < r') (hrR : r' < R) (hR : R ≤ 1)
    {F : ℂ → ℝ} (hFm : Measurable F) (hK : ∀ w, |F w| ≤ K)
    (hF : HarmonicOnNhd F (ball 0 1 ∩ ball 1 R))
    (ht : ∀ ψ : ℝ → ℝ, AngularTest ψ → (∀ t ∈ tsupport ψ, ‖cis t - 1‖ ≤ r') →
      Tendsto (fun n => ∫ w, sleeveDensity n ψ w * F w) atTop (𝓝 0))
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (hz' : z ∈ ball (1:ℂ) r) :
    |F z| ≤ 4 * K / r ^ 2 * (1 - z.re) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  let χ : ContDiffBump (1:ℂ) := ⟨r, r', hr, hrr⟩
  have hχ0 : ∀ ζ : ℂ, r' ≤ ‖ζ - 1‖ → χ ζ = 0 := fun ζ h =>
    χ.zero_of_le_dist (by rw [dist_eq_norm]; exact h)
  set ψ : ℝ → ℝ := fun t => half1 z t * χ (cis t) with hψd
  have hψ : AngularTest ψ := by
    have h1 := angular_of ((kernel_smooth hz1 1 (by simp)).mul
      (χ.contDiff.comp cis_smooth))
    simp only [one_mul] at h1
    have h2 : ψ = fun t => sharp t * (poissonKernel 0 z (cis t) * χ (cis t)) := by
      funext t; simp only [hψd, half1, mul_assoc]
    rw [h2]
    exact h1
  have hψs : ∀ t ∈ tsupport ψ, ‖cis t - 1‖ ≤ r' := by
    refine closure_minimal (fun t ht => ?_)
      (isClosed_le (cis_continuous.sub continuous_const).norm continuous_const)
    by_contra h
    exact ht (by simp only [hψd, hχ0 _ (not_le.1 h).le, mul_zero])
  set s : ℕ → ℝ → ℝ := fun n x => 1 - sleeveWidth n * (1 + x) with hs
  set L := 4 * K / r ^ 2 * (1 - z.re) with hL
  have hev : ∀ᶠ n in atTop, 2 * sleeveWidth n < 1 - (1 - (R - r')) := width_eventually (by linarith)
  have hs01 : ∀ n, ∀ x ∈ Ioo (0:ℝ) 1, 2 * sleeveWidth n < 1 - (1 - (R - r')) →
      0 < s n x ∧ s n x < 1 ∧ 1 - s n x < R - r' := by
    intro n x hx hn
    have := width_pos n
    have := width_le n
    simp only [hs]
    exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1], by nlinarith [hx.2]⟩
  -- the scaled points stay in the lens
  have hin : ∀ q : ℝ, 0 < q → q < 1 → 1 - q < R - r' → ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w - 1‖ ≤ r' →
      (q : ℂ) * w ∈ ball (0:ℂ) 1 ∩ ball 1 R := by
    intro q h0 h1 h2 w hw hw'
    have hq : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
    refine ⟨mem_ball_zero_iff.2 ?_, mem_ball_iff_norm.2 ?_⟩
    · rw [norm_mul, hq]; nlinarith [norm_nonneg w]
    · have e : (q : ℂ) * w - 1 = q * (w - 1) + ((q - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, hq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      nlinarith [norm_nonneg (w - 1)]
  have hharm : ∀ q : ℝ, 0 < q → q < 1 → 1 - q < R - r' → ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w - 1‖ ≤ r' →
      HarmonicAt (fun w => F ((q : ℂ) * w)) w := fun q h0 h1 h2 w hw hw' =>
    Lib.N80GreenDisk.harmonicAt_comp (u := F) (T := fun w => (q : ℂ) * w)
      (hF _ (hin q h0 h1 h2 w hw hw')) (analyticAt_const.mul analyticAt_id)
  have hdata : ∀ q : ℝ, 0 < q → q < 1 → 1 - q < R - r' →
      Data fun ζ => χ ζ * F ((q : ℂ) * ζ) := by
    intro q h0 h1 h2 ζ hζ
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : ‖ζ - 1‖ ≤ r'
    · exact χ.continuous.continuousAt.mul
        (hharm q h0 h1 h2 ζ (mem_sphere_zero_iff_norm.1 hζ).le h).1.continuousAt
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [(isOpen_lt continuous_const
        (continuous_id.sub continuous_const).norm).mem_nhds (not_le.1 h)] with w hw
      rw [hχ0 w (le_of_lt hw), zero_mul]
  have hpt : ∀ n, 2 * sleeveWidth n < 1 - (1 - (R - r')) → ∀ x ∈ Ioo (0:ℝ) 1,
      |F ((s n x : ℂ) * z) - pois (fun ζ => χ ζ * F ((s n x : ℂ) * ζ)) z| ≤ L := by
    intro n hn x hx
    obtain ⟨h0, h1, h2⟩ := hs01 n x hx hn
    refine lens_bound hr (G := fun w => F ((s n x : ℂ) * w)) (fun w hw => ?_) (fun w => hK _)
      (hdata _ h0 h1 h2) (fun w _ => ?_) (fun w _ hw => ?_) hz hz'
    · exact hharm _ h0 h1 h2 w (mem_closedBall_zero_iff.1 hw.1)
        ((mem_closedBall_iff_norm.1 hw.2).trans hrr.le)
    · rw [abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans (hK _)
    · rw [χ.one_of_mem_closedBall hw, one_mul]
  have hform : ∀ n, 2 * sleeveWidth n < 1 - (1 - (R - r')) → ∀ x,
      prof x * pois (fun ζ => χ ζ * F ((s n x : ℂ) * ζ)) z =
        (2 * Real.pi)⁻¹ * ∫ t, prof x * ψ t * F (spot n (x, t)) := by
    intro n hn x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · obtain ⟨h0, h1, h2⟩ := hs01 n x hx hn
      rw [pois_local (H := fun ζ => F ((s n x : ℂ) * ζ))
        (fun ζ h => hχ0 ζ ((hrR.le.trans hR).trans h)) (hdata _ h0 h1 h2) hz1]
      simp only [mul_assoc (prof x)]
      rw [integral_const_mul]
      have h3 : ∀ t, F ((s n x : ℂ) * cis t) = F (spot n (x, t)) := fun t => rfl
      simp only [h3, hψd]
      ring
    · simp [prof_zero hx]
  have hint : ∀ n, Integrable fun p : ℝ × ℝ => prof p.1 * ψ p.2 * F (spot n p) := fun n =>
    (weight_integrable hψ).mul_bdd (c := K)
      (hFm.comp (spot_continuous n).measurable).aestronglyMeasurable
      (Eventually.of_forall fun p => hK _)
  have hblim : Tendsto (fun n => ∫ x, prof x * pois (fun ζ => χ ζ * F ((s n x : ℂ) * ζ)) z)
      atTop (𝓝 0) := by
    have h4 := (ht ψ hψ hψs).const_mul (2 * Real.pi)⁻¹
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hev] with n hn
    rw [sleeve_polar n hψ F]
    simp only [hform n hn]
    rw [integral_const_mul]
    exact congrArg _ (integral_prod _ (hint n))
  have hsm : ∀ n, Measurable fun x : ℝ => F ((s n x : ℂ) * z) := fun n =>
    hFm.comp (by simp only [hs]; fun_prop)
  have haint : ∀ n, Integrable fun x => prof x * F ((s n x : ℂ) * z) := fun n =>
    prof_integrable.mul_bdd (c := K) (hsm n).aestronglyMeasurable (Eventually.of_forall fun x => hK _)
  have halim : Tendsto (fun n => ∫ x, prof x * F ((s n x : ℂ) * z)) atTop (𝓝 (F z)) := by
    have h2 : F z = ∫ x, prof x * F z := by rw [integral_mul_const, prof_integral, one_mul]
    rw [h2]
    refine tendsto_integral_of_dominated_convergence (fun x => prof x * K)
      (fun n => (haint n).aestronglyMeasurable) (prof_integrable.mul_const K)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prof_nonneg x)]
      exact mul_le_mul_of_nonneg_left (hK _) (prof_nonneg x)
    · have h3 : Tendsto (fun n => ((s n x : ℝ) : ℂ) * z) atTop (𝓝 z) := by
        have h4 : Tendsto (fun n => s n x) atTop (𝓝 1) := by
          simpa using (width_tendsto.mul_const (1 + x)).const_sub 1
        have h5 := (Complex.continuous_ofReal.tendsto 1).comp h4
        simpa using h5.mul_const z
      exact ((hF z ⟨hz, ball_subset_ball (hrr.trans hrR).le hz'⟩).1.continuousAt.tendsto.comp
        h3).const_mul _
  have hdiff : ∀ᶠ n in atTop, |(∫ x, prof x * F ((s n x : ℂ) * z)) -
      ∫ x, prof x * pois (fun ζ => χ ζ * F ((s n x : ℂ) * ζ)) z| ≤ L := by
    filter_upwards [hev] with n hn
    have h3 : Integrable fun x => prof x * pois (fun ζ => χ ζ * F ((s n x : ℂ) * ζ)) z := by
      simp only [hform n hn]
      exact (hint n).integral_prod_left.const_mul _
    rw [← integral_sub (haint n) h3, ← Real.norm_eq_abs]
    have h4 : ∫ x, prof x * L = L := by rw [integral_mul_const, prof_integral, one_mul]
    rw [← h4]
    refine norm_integral_le_of_norm_le (prof_integrable.mul_const L)
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (prof_nonneg x)]
      exact mul_le_mul_of_nonneg_left (hpt n hn x hx) (prof_nonneg x)
    · simp [prof_zero hx]
  have h2 := (halim.sub hblim).abs
  rw [sub_zero] at h2
  exact le_of_tendsto h2 hdiff

#print axioms local_vanish
end CriticalFK.P1133
