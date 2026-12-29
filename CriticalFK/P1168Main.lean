import CriticalFK.P1168Fourier
import CriticalFK.P1168Modes
import CriticalFK.P1085Plan

/-! P1168: one full-measure event for all angular tests and all rotations. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped Real ENNReal ContDiff ComplexConjugate
namespace CriticalFK.P1168
open S10 P205 P206 IGBlueprint.Lib.N79_1Cmn IGBlueprint.QMarkov

variable {W : Window} {d : ℂ → ℂ}

/-- The derivatives of the pulled modes grow polynomially in the mode number. -/
theorem mode_growth (hc : Chart W d) {k : ℕ} (hk : sleeve k ⊆ d '' points W) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (b : Bool) (z : ℂ),
      ‖iteratedFDeriv ℝ j (modeT W d k n b) z‖ ≤ C * ((n : ℝ) + 1) ^ j := by
  obtain ⟨g1, g2, g3⟩ := pull_test hc.diff hc.inj (base_smooth k) (sleeve_compact k)
    (fun z hz => density_off hz) hk
  set K := back W d '' sleeve k with hKdef
  have hK : IsCompact K :=
    (sleeve_compact k).image_of_continuousOn ((back_diff hc.diff hc.inj).continuousOn.mono hk)
  let O : Set ℂ := points W ∩ d ⁻¹' {0}ᶜ
  have hO : IsOpen O := hc.diff.continuousOn.isOpen_inter_preimage W.isOpen isOpen_compl_singleton
  have hKO : K ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨back_mem (hk hx), ?_⟩
    change d (back W d x) ≠ 0
    rw [chart_back (hk hx)]
    rintro rfl
    have := hx.1
    rw [norm_zero] at this
    linarith [width_le k]
  have hv : ContDiffOn ℝ ∞ (fun z => dir (d z)) O := by
    intro z hz
    have h1 : ContDiffAt ℝ ∞ d z :=
      ((hc.diff.analyticAt (W.isOpen.mem_nhds hz.1)).contDiffAt (n := ∞)).restrict_scalars ℝ
    exact ((dir_smooth hz.2).comp z h1).contDiffWithinAt
  obtain ⟨V, hV, hV1, hVK⟩ := exists_global hO hK hKO hv (fun z _ => norm_dir_le _)
  let B : ℂ → ℂ := fun z => (pull W d (base k) z : ℂ)
  have hB : ContDiff ℝ ∞ B := Complex.ofRealCLM.contDiff.comp g1
  have hBs : HasCompactSupport B := g2.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  obtain ⟨C, hC, hbd⟩ := pow_growth hV hV1 j B hB hBs
  refine ⟨C, hC, fun n b z => ?_⟩
  have he : ⇑(modeT W d k n b) = partL b ∘ fun z => V z ^ n • B z := by
    rw [modeT_coe hc hk]
    funext z
    by_cases hz : z ∈ K
    · have hzW := (hKO hz).1
      simp only [Function.comp_apply, B, hVK z hz, pull, indicator_of_mem hzW, mode]
      have e (x : ℂ) (r : ℝ) : x • (r : ℂ) = r • x := by
        rw [smul_eq_mul, mul_comm, Complex.real_smul]
      rw [e, map_smul, smul_eq_mul]
      ring
    · have h0 : pull W d (base k) z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (g3 h)
      have h1 : pull W d (mode k n b) z = pull W d (base k) z * partL b (dir (d z) ^ n) := by
        by_cases hzW : z ∈ points W
        · simp only [pull, indicator_of_mem hzW, mode]; ring
        · simp only [pull, indicator_of_notMem hzW, zero_mul]
      simp only [Function.comp_apply, B, h1, h0, Complex.ofReal_zero, smul_zero, map_zero, zero_mul]
  rw [he]
  have hs : ContDiff ℝ ∞ fun z => V z ^ n • B z := (hV.pow n).smul hB
  refine ((partL b).norm_iteratedFDeriv_comp_left (hs.contDiffAt (x := z))
    (by exact_mod_cast le_top)).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (partL_norm b)).trans (hbd n z)

/-- The sign of the imaginary part of a negative power. -/
def sg (n : ℤ) : ℝ := if 0 ≤ n then 1 else -1

theorem abs_sg (n : ℤ) : |sg n| = 1 := by unfold sg; split_ifs <;> simp

theorem re_term (a ζ : ℂ) (hζ : ‖ζ‖ = 1) (n : ℤ) :
    (a * ζ ^ n).re = a.re * partL false (ζ ^ n.natAbs) -
      a.im * sg n * partL true (ζ ^ n.natAbs) := by
  simp only [partL, Bool.false_eq_true, ite_false, ite_true, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [Complex.mul_re]
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simp [sg]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hn.le)
    obtain rfl : n = -(m : ℤ) := by omega
    have h1 : ζ ^ (-(m : ℤ)) = conj (ζ ^ m) := by
      rw [zpow_neg, zpow_natCast, Complex.inv_def, Complex.normSq_eq_norm_sq, norm_pow, hζ]
      simp
    have h2 : sg (-(m : ℤ)) = -1 := by unfold sg; rw [ite_eq_right (not_le.2 hn)]
    rw [h1, h2, Int.natAbs_neg, Int.natAbs_natCast, Complex.conj_re, Complex.conj_im]
    ring

/-- The part of a rotated sleeve test in the frequencies `±|n|`. -/
def piece (W : Window) (d : ℂ → ℂ) (k : ℕ) (a : ℤ → ℂ) (n : ℤ) : Test W :=
  (a n).re • modeT W d k n.natAbs false - ((a n).im * sg n) • modeT W d k n.natAbs true

theorem piece_apply (hc : Chart W d) {k : ℕ} (hk : sleeve k ⊆ d '' points W) (a : ℤ → ℂ)
    (n : ℤ) {z : ℂ} (hz : z ∈ points W) (h0 : d z ≠ 0) :
    piece W d k a n z = base k (d z) * ‖deriv d z‖ ^ 2 * (a n * dir (d z) ^ n).re := by
  change (a n).re * modeT W d k n.natAbs false z -
    ((a n).im * sg n) * modeT W d k n.natAbs true z = _
  rw [modeT_coe hc hk, modeT_coe hc hk, re_term _ _ (norm_dir h0)]
  simp only [pull, indicator_of_mem hz, mode]
  ring

theorem coef_le (a : ℤ → ℂ) (n : ℤ) : |(a n).re| ≤ ‖a n‖ ∧ |(a n).im * sg n| ≤ ‖a n‖ := by
  rw [abs_mul, abs_sg, mul_one]
  exact ⟨Complex.abs_re_le_norm _, Complex.abs_im_le_norm _⟩

theorem piece_growth (hc : Chart W d) {k : ℕ} (hk : sleeve k ⊆ d '' points W) (j : ℕ) :
    ∃ C : ℝ, ∀ (a : ℤ → ℂ) (n : ℤ) (z : ℂ), ‖iteratedFDeriv ℝ j (piece W d k a n) z‖ ≤
      C * (((n.natAbs : ℝ) + 1) ^ j * ‖a n‖) := by
  obtain ⟨C, hC, h⟩ := mode_growth hc hk j
  refine ⟨2 * C, fun a n z => ?_⟩
  have hd (b : Bool) : ContDiffAt ℝ j (modeT W d k n.natAbs b) z :=
    (modeT W d k n.natAbs b).contDiff.contDiffAt.of_le (by exact_mod_cast le_top)
  have he : iteratedFDeriv ℝ j (piece W d k a n) z =
      (a n).re • iteratedFDeriv ℝ j (modeT W d k n.natAbs false) z -
        ((a n).im * sg n) • iteratedFDeriv ℝ j (modeT W d k n.natAbs true) z := by
    rw [← iteratedFDeriv_const_smul_apply (hd false), ← iteratedFDeriv_const_smul_apply (hd true)]
    exact iteratedFDeriv_sub_apply (contDiffAt_const.smul (hd false))
      (contDiffAt_const.smul (hd true))
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := mul_le_mul (coef_le a n).1 (h n.natAbs false z) (norm_nonneg _) (norm_nonneg _)
  have h2 := mul_le_mul (coef_le a n).2 (h n.natAbs true z) (norm_nonneg _) (norm_nonneg _)
  linarith

/-- The Fourier series of a rotated sleeve test may be read by every field. -/
theorem field_series (hc : Chart W d) {k : ℕ} (hk : sleeve k ⊆ d '' points W) (T : Fld W)
    (θ : ℝ) {ψ : ℝ → ℝ} {c : ℤ → ℂ}
    (hs : ∀ m : ℕ, Summable fun n : ℤ => ((n.natAbs : ℝ) + 1) ^ m * ‖c n‖)
    (hf : ∀ ζ : ℂ, ‖ζ‖ = 1 → HasSum (fun n : ℤ => c n * ζ ^ n) (ψ ζ.arg : ℂ))
    (Φ : Test W) (hΦ : ⇑Φ = pull W d fun z => sleeveDensity k ψ (cis (-θ) * z)) :
    HasSum (fun n => T (piece W d k (fun n => c n * cis (-θ) ^ n) n)) (T Φ) := by
  set a : ℤ → ℂ := fun n => c n * cis (-θ) ^ n with ha
  have hcis : ‖cis (-θ)‖ = 1 := by simpa using norm_cis_mul (-θ) 1
  have hna (n : ℤ) : ‖a n‖ = ‖c n‖ := by
    rw [ha]; dsimp only; rw [norm_mul, norm_zpow, hcis, one_zpow, mul_one]
  have hK : IsCompact (back W d '' sleeve k) :=
    (sleeve_compact k).image_of_continuousOn ((back_diff hc.diff hc.inj).continuousOn.mono hk)
  have hm0 (n : ℕ) (b : Bool) : ∀ z ∉ back W d '' sleeve k, modeT W d k n b z = 0 := by
    intro z hz
    rw [modeT_coe hc hk]
    by_cases hzW : z ∈ points W
    · have : d z ∉ sleeve k := fun h => hz ⟨d z, h, back_chart hc.inj hzW⟩
      rw [pull, indicator_of_mem hzW, mode, base, density_off this, zero_mul, zero_mul]
    · rw [pull, indicator_of_notMem hzW]
  have hp0 (n : ℤ) : ∀ z ∉ back W d '' sleeve k, piece W d k a n z = 0 := by
    intro z hz
    change (a n).re * modeT W d k n.natAbs false z -
      ((a n).im * sg n) * modeT W d k n.natAbs true z = 0
    rw [hm0 _ _ z hz, hm0 _ _ z hz, mul_zero, mul_zero, sub_zero]
  choose C hC using fun j => piece_growth hc hk j
  refine hasSum_field T (piece W d k a) Φ hK (back_sub hk) hp0 (fun z => ?_)
    (fun j n => C j * (((n.natAbs : ℝ) + 1) ^ j * ‖c n‖)) (fun j => (hs j).mul_left _)
    (fun j n z => by simpa only [hna] using hC j a n z)
  by_cases hz : z ∈ back W d '' sleeve k
  · obtain ⟨x, hx, rfl⟩ := hz
    have hzW := back_mem (hk hx)
    set z := back W d x
    have h0 : d z ≠ 0 := by
      rw [chart_back (hk hx)]
      rintro rfl
      have := hx.1
      rw [norm_zero] at this
      linarith [width_le k]
    have hζ : ‖cis (-θ) * dir (d z)‖ = 1 := by rw [norm_mul, hcis, norm_dir h0, one_mul]
    have harg : (cis (-θ) * d z).arg = (cis (-θ) * dir (d z)).arg := by
      have hn : 0 < ‖d z‖ := norm_pos_iff.2 h0
      have : cis (-θ) * d z = (‖d z‖ : ℂ) * (cis (-θ) * dir (d z)) := by
        rw [dir]
        have : (‖d z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
        field_simp
      rw [this, Complex.arg_real_mul _ hn]
    have h1 := (Complex.hasSum_re (hf _ hζ)).mul_left (base k (d z) * ‖deriv d z‖ ^ 2)
    have hbase : base k (cis (-θ) * d z) = base k (d z) := by
      unfold base sleeveDensity
      rw [norm_cis_mul]
    have hL : Φ z = base k (d z) * ‖deriv d z‖ ^ 2 *
        ((ψ (cis (-θ) * dir (d z)).arg : ℂ)).re := by
      rw [hΦ, pull, indicator_of_mem hzW, density_eq, hbase, harg, Complex.ofReal_re]
      ring
    rw [hL, ← h1.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [piece_apply hc hk a n hzW h0, mul_zpow, ha]
    dsimp only
    rw [mul_assoc (c n)]
  · rw [tsum_congr fun n => hp0 n z hz, tsum_zero, hΦ]
    by_cases hzW : z ∈ points W
    · have : d z ∉ sleeve k := fun h => hz ⟨d z, h, back_chart hc.inj hzW⟩
      have h2 : cis (-θ) * d z ∉ sleeve k := fun h => this (by
        simpa only [sleeve, mem_ofPred_eq, norm_cis_mul] using h)
      rw [pull, indicator_of_mem hzW, density_off h2, zero_mul]
    · rw [pull, indicator_of_notMem hzW]

/-- One event of full measure for all rotations and all angular tests. -/
theorem regularity : P1085.GaussianSleeveRegularity := by
  intro U d hc c hcl
  filter_upwards [uniform_modes hc hcl] with h hh θ ψ hψ
  obtain ⟨s, hs0, hs⟩ := hh
  obtain ⟨a, ha, hf⟩ := angular_series hψ
  let T : Fld U := h - regular U c
  have hT (φ : Test U) : T φ = h φ - ∫ z, c z * φ z := by
    rw [← Lib.N25_2.regular_apply hcl]; rfl
  have hcis : ‖cis (-θ)‖ = 1 := by simpa using norm_cis_mul (-θ) 1
  have hS := (ha 1).mul_left 2
  have hlim : Tendsto (fun k => s k * ∑' n : ℤ, 2 * (((n.natAbs : ℝ) + 1) ^ 1 * ‖a n‖))
      atTop (𝓝 0) := by simpa using hs0.mul_const _
  refine squeeze_zero_norm' ?_ hlim
  have hgood := sleeve_good_tests (chart_rotate hc (-θ)) hψ
  simp only [pull_rotate hc.diff] at hgood
  filter_upwards [hs, sleeve_image hc, hgood] with k h1 hk h2
  set Φ : Test U := asTest U (pull U d fun z => sleeveDensity k ψ (cis (-θ) * z)) with hΦdef
  have hΦ : ⇑Φ = pull U d fun z => sleeveDensity k ψ (cis (-θ) * z) :=
    asTest_coe h2.1 h2.2.1 h2.2.2
  have h3 := field_series hc hk T θ ha hf Φ hΦ
  have h4 : h Φ - ∫ z, c z * pull U d (fun w => sleeveDensity k ψ (cis (-θ) * w)) z = T Φ := by
    rw [hT, hΦ]
  rw [h4, ← h3.tsum_eq, ← tsum_mul_left]
  refine tsum_of_norm_bounded (hS.mul_left (s k)).hasSum fun n => ?_
  set e : ℤ → ℂ := fun n => a n * cis (-θ) ^ n with he
  have hne : ‖e n‖ = ‖a n‖ := by
    rw [he]; dsimp only; rw [norm_mul, norm_zpow, hcis, one_zpow, mul_one]
  have h5 : T (piece U d k e n) = (e n).re * T (modeT U d k n.natAbs false) -
      ((e n).im * sg n) * T (modeT U d k n.natAbs true) := by
    unfold piece
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hb (b : Bool) : |T (modeT U d k n.natAbs b)| ≤ s k * ((n.natAbs : ℝ) + 1) := by
    rw [hT]; exact h1 _ b
  rw [h5, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h6 := mul_le_mul (coef_le e n).1 (hb false) (abs_nonneg _) (norm_nonneg _)
  have h7 := mul_le_mul (coef_le e n).2 (hb true) (abs_nonneg _) (norm_nonneg _)
  rw [hne] at h6 h7
  rw [pow_one]
  linarith

theorem Gap1_of : CriticalFK.P1085.Gap1 := regularity

end CriticalFK.P1168
