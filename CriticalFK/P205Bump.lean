import CriticalFK.S10DefsTraces
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import IGBlueprint.Lib.N4_7Inv

/-! P205: the sleeve density is a smooth function with compact support in the disk, and
integrals against it are averages over radii and angles (U6.1f, second clause). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint CriticalFK.S10
open scoped ContDiff
namespace CriticalFK.P205

theorem bump_eq (t : ℝ) : sleeveBump t = expNegInvGlue t * expNegInvGlue (1 - t) := by
  unfold sleeveBump
  split_ifs with h
  · have h1 : ¬ t ≤ 0 := not_le.2 h.1
    have h2 : ¬ 1 - t ≤ 0 := by linarith [h.2]
    simp only [expNegInvGlue, ite_eq_right h1, ite_eq_right h2, ← Real.exp_add]
    congr 1
    have : t ≠ 0 := h.1.ne'
    have : 1 - t ≠ 0 := by linarith [h.2]
    field_simp
    ring
  · rcases le_or_gt t 0 with h1 | h1
    · rw [expNegInvGlue.zero_of_nonpos h1, zero_mul]
    · rw [expNegInvGlue.zero_of_nonpos (x := 1 - t) (by by_contra h2; exact h ⟨h1, by linarith⟩),
        mul_zero]

theorem bump_smooth : ContDiff ℝ ∞ sleeveBump := by
  rw [show sleeveBump = fun t => expNegInvGlue t * expNegInvGlue (1 - t) from funext bump_eq]
  exact expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem bump_nonneg (t : ℝ) : 0 ≤ sleeveBump t := by
  rw [bump_eq]; exact mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem bump_zero {t : ℝ} (h : t ∉ Ioo (0:ℝ) 1) : sleeveBump t = 0 := ite_eq_right h

theorem bump_support : HasCompactSupport sleeveBump :=
  HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1)) fun _ h =>
    bump_zero fun h' => h (Ioo_subset_Icc_self h')

theorem bump_integrable : Integrable sleeveBump :=
  bump_smooth.continuous.integrable_of_hasCompactSupport bump_support

theorem bump_integral_pos : 0 < ∫ t, sleeveBump t := by
  refine bump_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero bump_support
    bump_nonneg (x := 1 / 2) ?_
  rw [bump_eq]
  exact (mul_pos (expNegInvGlue.pos_of_pos (by norm_num))
    (expNegInvGlue.pos_of_pos (by norm_num))).ne'

theorem width_pos (n : ℕ) : 0 < sleeveWidth n := by unfold sleeveWidth; positivity

theorem width_le (n : ℕ) : sleeveWidth n ≤ 1 / 4 := by
  unfold sleeveWidth
  calc (2:ℝ) ^ (-(n : ℤ) - 2) ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = 1 / 4 := by norm_num

theorem width_tendsto : Tendsto sleeveWidth atTop (𝓝 0) := by
  have : sleeveWidth = fun n : ℕ => (1 / 4 : ℝ) * (1 / 2) ^ n := by
    funext n
    unfold sleeveWidth
    rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast]
    simp
    ring
  rw [this]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul (1 / 4 : ℝ)

/-- The density lives on the annulus. -/
theorem density_zero {n : ℕ} {ψ : ℝ → ℝ} {z : ℂ}
    (h : ¬ (1 - 2 * sleeveWidth n < ‖z‖ ∧ ‖z‖ < 1 - sleeveWidth n)) : sleeveDensity n ψ z = 0 := by
  unfold sleeveDensity
  rw [bump_zero, zero_mul, zero_div]
  intro ⟨h1, h2⟩
  have hw := width_pos n
  rw [sub_pos, one_lt_div hw] at h1
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hw] at h2
  exact h ⟨by linarith, by linarith⟩

theorem arg_smooth {ψ : ℝ → ℝ} (hψ : AngularTest ψ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ => ψ w.arg) z := by
  by_cases hs : z ∈ Complex.slitPlane
  · refine hψ.1.contDiffAt.comp z ?_
    have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.log w).im) z :=
      Complex.imCLM.contDiff.contDiffAt.comp z
        (((Complex.contDiffAt_log hs (n := ∞)).restrict_scalars ℝ))
    simpa [Complex.log_im] using h1
  · have hK : IsCompact (tsupport ψ) := hψ.2.1
    have hre : z.re < 0 ∧ z.im = 0 := by
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      refine ⟨lt_of_le_of_ne hs.1 fun h => hz (Complex.ext h hs.2), hs.2⟩
    have hπ : Real.pi ∉ tsupport ψ := fun h => lt_irrefl _ (hψ.2.2 h).2
    have hπ' : -Real.pi ∉ tsupport ψ := fun h => lt_irrefl _ (hψ.2.2 h).1
    have ho : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
    have h1 : ∀ᶠ t in 𝓝 Real.pi, ψ t = 0 := by
      filter_upwards [ho.mem_nhds hπ] with t ht using image_eq_zero_of_notMem_tsupport ht
    have h2 : ∀ᶠ t in 𝓝 (-Real.pi), ψ t = 0 := by
      filter_upwards [ho.mem_nhds hπ'] with t ht using image_eq_zero_of_notMem_tsupport ht
    have h3 : ∀ᶠ w in 𝓝[{w : ℂ | 0 ≤ w.im}] z, ψ w.arg = 0 := by
      have := (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hre.1 hre.2).tendsto
      rw [Complex.arg_eq_pi_iff.2 hre] at this
      exact this.eventually h1
    have h4 : ∀ᶠ w in 𝓝[{w : ℂ | w.im < 0}] z, ψ w.arg = 0 :=
      (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre.1 hre.2).eventually h2
    have h5 : ∀ᶠ w in 𝓝 z, ψ w.arg = 0 := by
      have hu : (univ : Set ℂ) = {w : ℂ | 0 ≤ w.im} ∪ {w : ℂ | w.im < 0} := by
        ext w; simp [le_or_gt]
      rw [← nhdsWithin_univ, hu, nhdsWithin_union]
      exact eventually_sup.2 ⟨h3, h4⟩
    exact contDiffAt_const.congr_of_eventuallyEq h5

theorem density_smooth (n : ℕ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ContDiff ℝ ∞ (sleeveDensity n ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds z (show (0:ℝ) < 1 / 2 by norm_num)] with w hw
    refine density_zero fun h => ?_
    rw [hz, mem_ball_zero_iff] at hw
    linarith [h.1, width_le n]
  · have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
    have hc : sleeveWidth n * ‖z‖ * ∫ t, sleeveBump t ≠ 0 :=
      mul_ne_zero (mul_ne_zero (width_pos n).ne' (norm_ne_zero_iff.2 hz)) bump_integral_pos.ne'
    exact ((bump_smooth.contDiffAt.comp z (((contDiffAt_const.sub hn).div_const _).sub
      contDiffAt_const)).mul (arg_smooth hψ hz)).div
        ((contDiffAt_const.mul hn).mul contDiffAt_const) hc

/-- The closed annulus which carries the density. -/
def sleeve (n : ℕ) : Set ℂ := {z | 1 - 2 * sleeveWidth n ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - sleeveWidth n}

theorem sleeve_compact (n : ℕ) : IsCompact (sleeve n) := by
  refine (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset ?_ fun z hz => ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · rw [mem_closedBall_zero_iff]; linarith [hz.2, width_pos n]

theorem sleeve_sub (n : ℕ) : sleeve n ⊆ D := fun z hz => by
  show z ∈ ball (0:ℂ) 1
  rw [mem_ball_zero_iff]; linarith [hz.2, width_pos n]

theorem density_off {n : ℕ} {ψ : ℝ → ℝ} {z : ℂ} (h : z ∉ sleeve n) : sleeveDensity n ψ z = 0 :=
  density_zero fun h' => h ⟨h'.1.le, h'.2.le⟩

theorem density_tsupport (n : ℕ) (ψ : ℝ → ℝ) : tsupport (sleeveDensity n ψ) ⊆ sleeve n :=
  closure_minimal (fun _ hz => by_contra fun h => hz (density_off h)) (sleeve_compact n).isClosed

theorem points_dWin : points dWin = D := by
  show interior D = D
  exact isOpen_ball.interior_eq

/-- **U6.1f, second clause.** -/
theorem sleeveTest_apply (n : ℕ) (ψ : ℝ → ℝ) (hψ : AngularTest ψ) (z : ℂ) :
    sleeveTest n ψ z = sleeveDensity n ψ z :=
  Lib.N4_7Inv.asTest_apply_of _ (density_smooth n hψ)
    ((sleeve_compact n).of_isClosed_subset (isClosed_tsupport _) (density_tsupport n ψ))
    (by rw [points_dWin]; exact (density_tsupport n ψ).trans (sleeve_sub n)) z

end CriticalFK.P205
