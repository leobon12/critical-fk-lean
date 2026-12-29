import CriticalFK.P206SleeveCharts
import CriticalFK.P1168Series
import IGBlueprint.Lib.N79_1DiscLimit

/-! P1168: angular modes in the sleeves. Their variances are bounded
uniformly in the mode number, so one event serves all modes at once. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped Real ENNReal ContDiff
namespace CriticalFK.P1168
open S10 P205 P206 IGBlueprint.Lib.N79_1Cmn IGBlueprint.QMarkov LQGMetric QuantumZipper

def dir (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

/-- The radial part of the sleeve density. -/
def base (k : ℕ) : ℂ → ℝ := sleeveDensity k fun _ => 1

theorem density_eq (k : ℕ) (ψ : ℝ → ℝ) (z : ℂ) :
    sleeveDensity k ψ z = base k z * ψ z.arg := by
  unfold base sleeveDensity
  ring

theorem norm_dir {z : ℂ} (hz : z ≠ 0) : ‖dir z‖ = 1 := by
  rw [dir, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]

theorem norm_dir_le (z : ℂ) : ‖dir z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [dir, hz]
  · exact (norm_dir hz).le

theorem dir_smooth {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ dir z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => ((‖w‖ : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)
  have h2 : dir = fun w : ℂ => w * ((‖w‖ : ℝ) : ℂ)⁻¹ := funext fun w => div_eq_mul_inv _ _
  rw [h2]
  exact contDiffAt_id.mul (h1.inv (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)))

theorem base_near (k : ℕ) : ∀ᶠ z in 𝓝 (0 : ℂ), base k z = 0 := by
  filter_upwards [ball_mem_nhds (0 : ℂ) (show (0:ℝ) < 1 / 2 by norm_num)] with w hw
  refine density_zero fun h => ?_
  rw [mem_ball_zero_iff] at hw
  linarith [h.1, width_le k]

theorem base_smooth (k : ℕ) : ContDiff ℝ ∞ (base k) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (base_near k)
  · have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
    have hc : sleeveWidth k * ‖z‖ * ∫ t, sleeveBump t ≠ 0 :=
      mul_ne_zero (mul_ne_zero (width_pos k).ne' (norm_ne_zero_iff.2 hz)) bump_integral_pos.ne'
    exact ((bump_smooth.contDiffAt.comp z (((contDiffAt_const.sub hn).div_const _).sub
      contDiffAt_const)).mul contDiffAt_const).div
        ((contDiffAt_const.mul hn).mul contDiffAt_const) hc

def partL (b : Bool) : ℂ →L[ℝ] ℝ := if b then Complex.imCLM else Complex.reCLM

theorem partL_norm (b : Bool) : ‖partL b‖ ≤ 1 := by
  cases b <;> simp [partL]

theorem partL_le (b : Bool) (z : ℂ) : |partL b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

/-- Mode `(n,b)` in the sleeve `k`. -/
def mode (k n : ℕ) (b : Bool) (z : ℂ) : ℝ := base k z * partL b (dir z ^ n)

theorem mode_smooth (k n : ℕ) (b : Bool) : ContDiff ℝ ∞ (mode k n b) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [base_near k] with w hw
    rw [mode, hw, zero_mul]
  · exact (base_smooth k).contDiffAt.mul
      ((partL b).contDiff.contDiffAt.comp z ((dir_smooth hz).pow n))

theorem mode_le (k n : ℕ) (b : Bool) (z : ℂ) :
    |mode k n b z| ≤ 2 * 1 / (sleeveWidth k * ∫ t, sleeveBump t) := by
  rw [mode, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ((partL_le b _).trans ?_)).trans
    (sleeveDensity_le k zero_le_one (fun _ => by simp) z)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_dir_le z)

/-- The mode as a test of the window. -/
def modeT (W : Window) (d : ℂ → ℂ) (k n : ℕ) (b : Bool) : Test W :=
  asTest W (pull W d (mode k n b))

variable {W : Window} {d : ℂ → ℂ}

theorem modeT_coe (hc : Chart W d) {k : ℕ} (hk : sleeve k ⊆ d '' points W) (n : ℕ) (b : Bool) :
    ⇑(modeT W d k n b) = pull W d (mode k n b) := by
  obtain ⟨h1, h2, h3⟩ := pull_test hc.diff hc.inj (mode_smooth k n b) (sleeve_compact k)
    (fun z hz => by rw [mode, base, density_off hz, zero_mul]) hk
  exact asTest_coe h1 h2 (h3.trans (back_sub hk))

theorem mode_cov (hc : Chart W d) : ∀ᶠ k in atTop, ∀ (n : ℕ) (b : Bool),
    zeroGFFTestCov W (modeT W d k n b) (modeT W d k n b) ≤
      (256 * Real.pi ^ 2 / (∫ t, sleeveBump t) ^ 2) * (1 / 2) ^ k := by
  filter_upwards [sleeve_rim_image hc, sleeve_image hc] with k hk hk' n b
  refine (cov_rim hc (mul_pos (by norm_num) (width_pos k)) hk
    (div_nonneg (by norm_num) (mul_nonneg (width_pos k).le bump_integral_pos.le))
    (fun z hz => by rw [mode, base, sleeveDensity_off_rim k _ z hz, zero_mul])
    (mode_le k n b) (modeT_coe hc hk' n b)).trans_eq ?_
  have hε := (width_pos k).ne'
  have hI := bump_integral_pos.ne'
  calc _ = 1024 * Real.pi ^ 2 * sleeveWidth k / (∫ t, sleeveBump t) ^ 2 := by
        (field_simp; ring)
    _ = _ := by rw [sleeveWidth_eq]; ring

/-- One event of full measure: all centred modes of a thin sleeve are small,
up to a linear factor in the mode number. -/
theorem uniform_modes (hc : Chart W d) {c : ℂ → ℝ} (hcl : LocallyIntegrableOn c (points W)) :
    ∀ᵐ h ∂gffLaw W c, ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ (n : ℕ) (b : Bool),
        |h (modeT W d k n b) - ∫ z, c z * modeT W d k n b z| ≤ s k * ((n : ℝ) + 1) := by
  obtain ⟨hP, -, hX⟩ := Lib.N25_2.gff_gffLaw hc.adm hcl
  let X : ℕ → ℕ × Bool → Fld W → ℝ := fun k p h =>
    h (modeT W d k p.1 p.2) - ∫ z, c z * modeT W d k p.1 p.2 z
  have hXm (k p) : Measurable (X k p) := hX.measurable (modeT W d k p.1 p.2)
  let w : ℕ × Bool → ℝ := fun p => (((p.1 : ℝ) + 1) ^ 2)⁻¹
  have hw0 (p) : 0 < w p := by dsimp only [w]; positivity
  have hw : Summable w := by
    have h1 : Summable fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ := by
      have := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).2
        (Real.summable_nat_pow_inv.2 (by norm_num))
      simpa using this
    have h2 := h1.mul_of_nonneg (g := fun _ : Bool => (1 : ℝ)) (Summable.of_finite)
      (fun n => by positivity) (fun _ => zero_le_one)
    simpa [w] using h2
  let F : ℕ → Fld W → ℝ≥0∞ := fun k h => ∑' p, ENNReal.ofReal (w p * X k p h ^ 2)
  have hFt (k p) : Measurable fun h => ENNReal.ofReal (w p * X k p h ^ 2) :=
    (((hXm k p).pow_const 2).const_mul _).ennreal_ofReal
  have hFm (k) : Measurable (F k) := Measurable.tsum fun p => hFt k p
  set A : ℝ := 256 * Real.pi ^ 2 / (∫ t, sleeveBump t) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  let C : ℝ≥0∞ := (∑' p, ENNReal.ofReal (w p)) * ENNReal.ofReal A
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (hw.tsum_ofReal_ne_top) ENNReal.ofReal_ne_top
  have hint : ∀ᶠ k in atTop, ∫⁻ h, F k h ∂gffLaw W c ≤ C * ((2 : ℝ≥0∞)⁻¹) ^ k := by
    filter_upwards [mode_cov hc] with k hk
    have e : (ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) = ((2 : ℝ≥0∞)⁻¹) ^ k := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    rw [lintegral_tsum fun p => (hFt k p).aemeasurable]
    calc _ ≤ ∑' p, ENNReal.ofReal (w p) * (ENNReal.ofReal A * ((2 : ℝ≥0∞)⁻¹) ^ k) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          set T := modeT W d k p.1 p.2 with hT
          have hm := hX.measurable T
          have hL : MemLp (X k p) 2 (gffLaw W c) :=
            (hX.gaussian.hasGaussianLaw_eval T).memLp_two
          have hv : ∫ h, X k p h ^ 2 ∂gffLaw W c = zeroGFFTestCov W T T := by
            have h1 := variance_of_integral_eq_zero hm.aemeasurable (hX.centered T)
            have h2 := covariance_self (μ := gffLaw W c) hm.aemeasurable
            exact h1.symm.trans (h2.symm.trans (hX.covariance_eq T T))
          rw [← ofReal_integral_eq_lintegral_ofReal (hL.integrable_sq.const_mul _)
            (Eventually.of_forall fun _ => mul_nonneg (hw0 p).le (sq_nonneg _)),
            integral_const_mul, hv, ENNReal.ofReal_mul (hw0 p).le, ← e, ← ENNReal.ofReal_mul hA0]
          gcongr
          exact hk p.1 p.2
      _ = _ := by rw [ENNReal.tsum_mul_right, mul_assoc]
  have hfin : ∀ᶠ k in atTop, ∀ᵐ h ∂gffLaw W c, F k h < ⊤ := by
    filter_upwards [hint] with k hk
    refine ae_lt_top (hFm k) (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ?_) hk)
    exact ENNReal.pow_ne_top (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfin
  have hfin' : ∀ᵐ h ∂gffLaw W c, ∀ k, N ≤ k → F k h < ⊤ :=
    ae_all_iff.2 fun k => by
      by_cases hk : N ≤ k
      · filter_upwards [hN k hk] with h hh _ using hh
      · exact Eventually.of_forall fun _ h => absurd h hk
  have hlim : ∀ᵐ h ∂gffLaw W c, Tendsto (fun k => √(F k h).toReal) atTop (𝓝 0) := by
    refine Lib.N25_5BankDyadic.ae_tendsto_zero_of_geometric_sq
      (fun k => (hFm k).ennreal_toReal.sqrt.aemeasurable) hC ?_
    filter_upwards [hint] with k hk
    refine (lintegral_mono fun h => ?_).trans hk
    dsimp only
    rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  filter_upwards [hfin', hlim] with h h1 h2
  refine ⟨_, h2, ?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk n b
  have h3 : ENNReal.ofReal (w (n, b) * X k (n, b) h ^ 2) ≤ F k h :=
    ENNReal.le_tsum (f := fun p => ENNReal.ofReal (w p * X k p h ^ 2)) (n, b)
  have h4 := (ENNReal.ofReal_le_iff_le_toReal (h1 k hk).ne).1 h3
  have h5 : X k (n, b) h ^ 2 ≤ (F k h).toReal * ((n : ℝ) + 1) ^ 2 := by
    have h6 : w (n, b) = (((n : ℝ) + 1) ^ 2)⁻¹ := rfl
    rwa [h6, inv_mul_le_iff₀ (by positivity), mul_comm] at h4
  change |X k (n, b) h| ≤ _
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity),
    ← Real.sqrt_mul ENNReal.toReal_nonneg]
  exact Real.abs_le_sqrt h5

end CriticalFK.P1168
