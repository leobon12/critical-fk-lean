import CriticalFK.F03ComplexRoot
import CriticalFK.F03Arcsine

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

def ellipticRadicand (σ : ℂ) (θ : ℝ) : ℂ :=
  σ * (cos θ : ℂ) ^ 2 + (sin θ : ℂ) ^ 2

lemma ellipticRadicand_continuous (σ : ℂ) : Continuous (ellipticRadicand σ) := by
  unfold ellipticRadicand
  fun_prop

lemma ellipticRadicand_norm_le_one {σ : ℂ} (hσ : ‖σ‖ ≤ 1) (θ : ℝ) :
    ‖ellipticRadicand σ θ‖ ≤ 1 := by
  have hs := cos_sq_add_sin_sq θ
  calc
    _ ≤ ‖σ * (cos θ : ℂ) ^ 2‖ + ‖(sin θ : ℂ) ^ 2‖ := norm_add_le _ _
    _ = ‖σ‖ * cos θ ^ 2 + sin θ ^ 2 := by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hσ) (sq_nonneg (cos θ))]

lemma ellipticRoot_zero {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    Complex.sqrt (ellipticRadicand 0 θ) = (sin θ : ℂ) := by
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
  simp only [ellipticRadicand, zero_mul, zero_add, ← Complex.ofReal_pow]
  rw [complexSqrt_ofReal (sq_nonneg _), Real.sqrt_sq hs]

lemma complexJplus_zero : complexJplus 0 = 2 / (π : ℂ) := by
  have he : (∫ θ : ℝ in 0..π / 2, Complex.sqrt (ellipticRadicand 0 θ)) = 1 := by
    calc
      _ = ∫ θ : ℝ in 0..π / 2, (sin θ : ℂ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
        intro θ hθ
        exact ellipticRoot_zero hθ
      _ = _ := by rw [intervalIntegral.integral_ofReal, integral_sin]; simp
  change (2 / (π : ℂ)) * (∫ θ : ℝ in 0..π / 2, Complex.sqrt (ellipticRadicand 0 θ)) = _
  rw [he, mul_one]

/-- The first elliptic estimate holds even without a sector restriction. -/
theorem complexJplus_tendsto_zero :
    Tendsto complexJplus (𝓝 0) (𝓝 (2 / (π : ℂ))) := by
  let F : ℂ → ℝ → ℂ := fun σ θ => Complex.sqrt (ellipticRadicand σ θ)
  have hp : (0 : ℝ) ≤ π / 2 := by positivity
  have hm (σ : ℂ) : AEStronglyMeasurable (F σ) (volume.restrict (uIoc 0 (π / 2))) :=
    (complexSqrt_measurable.comp (ellipticRadicand_continuous σ).measurable).aestronglyMeasurable
  have hb : ∀ᶠ σ : ℂ in 𝓝 0, ∀ θ : ℝ, ‖F σ θ‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with σ hσ θ
    have hn : ‖σ‖ ≤ 1 := (by simpa only [Metric.mem_ball, dist_zero_right] using hσ : ‖σ‖ < 1).le
    dsimp [F]
    rw [norm_complexSqrt]
    exact Real.sqrt_le_one.mpr (ellipticRadicand_norm_le_one hn θ)
  have hlimθ (θ : ℝ) : Tendsto (fun σ : ℂ => F σ θ) (𝓝 0) (𝓝 (F 0 θ)) := by
    have hz : 0 ≤ (ellipticRadicand 0 θ).re := by
      simp only [ellipticRadicand, zero_mul, zero_add, ← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_nonneg _
    have hin : ContinuousAt (fun σ : ℂ => ellipticRadicand σ θ) 0 := by
      unfold ellipticRadicand; fun_prop
    exact (Complex.continuousAt_sqrt (Or.inl hz)).tendsto.comp hin.tendsto
  have hi := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := π / 2) (F := F) (f := F 0) (fun _ => (1 : ℝ))
    (Eventually.of_forall hm)
    (hb.mono (fun σ hσ => Eventually.of_forall (fun θ _ => hσ θ)))
    (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall (fun θ _ => hlimθ θ))
  have h := hi.const_mul (2 / (π : ℂ))
  change Tendsto complexJplus (𝓝 0) (𝓝 (complexJplus 0)) at h
  rwa [complexJplus_zero] at h

lemma complexJplus_sector_limit (ε : ℝ) :
    Tendsto complexJplus (sectorFilter ε) (𝓝 (2 / (π : ℂ))) :=
  complexJplus_tendsto_zero.mono_left nhdsWithin_le_nhds

end CriticalFK.F03
