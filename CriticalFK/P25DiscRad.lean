import CriticalFK.P25DiscMean
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! P25: the radial weight `1/(1-|x|²)` on the disc, and the mean of a harmonic function. -/
noncomputable section
open Set Filter Topology Metric Complex Real MeasureTheory
open scoped ENNReal
namespace CriticalFK.P25.Disc

theorem lintegral_polar {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s *
      ∫⁻ θ in Ioo (-π) π, F (circleMap 0 s θ) := by
  have hc : Continuous fun p : ℝ × ℝ => circleMap 0 p.1 p.2 := by unfold circleMap; fun_prop
  have hG : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F (circleMap 0 p.1 p.2) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hF.comp hc.measurable)
  have e : ∀ p : ℝ × ℝ, ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) =
      ENNReal.ofReal p.1 * F (circleMap 0 p.1 p.2) := fun p => by
    rw [smul_eq_mul, Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  rw [← Complex.lintegral_comp_polarCoord_symm, lintegral_congr e, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hG.aemeasurable]
  refine lintegral_congr fun s => ?_
  exact lintegral_const_mul (f := fun θ => F (circleMap 0 s θ)) (ENNReal.ofReal s)
    (hF.comp (continuous_circleMap 0 s).measurable)

/-- The mean of a nonnegative function which is harmonic in a larger disc, against a radial
weight. -/
theorem lintegral_radial {r ρ : ℝ} (hρ : ρ ≤ r) {f : ℂ → ℝ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball 0 r)) (h0 : ∀ x ∈ ball (0 : ℂ) r, 0 ≤ f x)
    {W : ℝ → ℝ} (hW : ContinuousOn W (Ico 0 r)) (hW0 : ∀ t ∈ Ico 0 r, 0 ≤ W t) :
    ∫⁻ x in ball (0 : ℂ) ρ, ENNReal.ofReal (W ‖x‖ * f x) =
      ∫⁻ x in ball (0 : ℂ) ρ, ENNReal.ofReal (W ‖x‖ * f 0) := by
  classical
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball hρ
  have hfc : ContinuousOn f (ball 0 r) := fun x hx =>
    (hf x hx).1.continuousAt.continuousWithinAt
  -- one radius
  have key : ∀ g : ℂ → ℝ, ContinuousOn g (ball 0 r) →
      ∫⁻ x in ball (0 : ℂ) ρ, ENNReal.ofReal (W ‖x‖ * g x) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π,
          (ball (0 : ℂ) ρ).indicator (fun x => ENNReal.ofReal (W ‖x‖ * g x))
            (circleMap 0 s θ) := by
    intro g hg
    set F : ℂ → ℝ≥0∞ := (ball (0 : ℂ) ρ).indicator fun x => ENNReal.ofReal (W ‖x‖ * g x) with hF
    have hWc : ContinuousOn (fun x : ℂ => W ‖x‖ * g x) (ball 0 ρ) := by
      refine (hW.comp continuous_norm.continuousOn fun x hx => ?_).mul (hg.mono hsub)
      exact ⟨norm_nonneg x, by simpa using hsub hx⟩
    have hFm : Measurable F := by
      have e : F = (ball (0 : ℂ) ρ).piecewise (fun x => ENNReal.ofReal (W ‖x‖ * g x))
          (0 : ℂ → ℝ≥0∞) := by
        rw [hF, piecewise_eq_indicator]
      rw [e]
      exact (ENNReal.continuous_ofReal.comp_continuousOn hWc).measurable_piecewise
        continuousOn_const isOpen_ball.measurableSet
    rw [← lintegral_indicator isOpen_ball.measurableSet, ← hF, lintegral_polar hFm]
  rw [key f hfc, key (fun _ => f 0) continuousOn_const]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : (0 : ℝ) < s := hs
  congr 1
  have hn : ∀ θ, ‖circleMap 0 s θ‖ = s := fun θ => by simp [abs_of_pos hs0]
  by_cases hsρ : s < ρ
  · have hin : ∀ θ, circleMap 0 s θ ∈ ball (0 : ℂ) ρ := fun θ => by
      rw [mem_ball_zero_iff, hn]; exact hsρ
    simp only [indicator_of_mem (hin _), hn]
    have hsr : s < r := hsρ.trans_le hρ
    have hWs := hW0 s ⟨hs0.le, hsr⟩
    have hcm : Continuous fun θ => f (circleMap 0 s θ) :=
      hfc.comp_continuous (continuous_circleMap 0 s) fun θ => hsub (hin θ)
    have hav : circleAverage f 0 s = f 0 :=
      InnerProductSpace.HarmonicOnNhd.circleAverage_eq (fun x hx => hf x (by
        rw [abs_of_pos hs0] at hx
        exact closedBall_subset_ball hsr hx))
    rw [circleAverage_eq_integral_add (-π)] at hav
    have hint : ∫ θ in (-π)..π, f (circleMap 0 s θ) = 2 * π * f 0 := by
      have h1 := intervalIntegral.integral_comp_add_right
        (a := 0) (b := 2 * π) (fun θ => f (circleMap 0 s θ)) (-π)
      have h2 : (0 : ℝ) + -π = -π := by ring
      have h3 : 2 * π + -π = π := by ring
      rw [h2, h3] at h1
      rw [← h1, ← hav, smul_eq_mul]
      field_simp
    have hπ : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
    have hI : ∀ g : ℝ → ℝ, Continuous g → (∀ θ, 0 ≤ g θ) →
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (W s * g θ) =
          ENNReal.ofReal (W s * ∫ θ in (-π)..π, g θ) := by
      intro g hg hg0
      rw [intervalIntegral.integral_of_le hπ, ← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal]
      · exact setLIntegral_congr Ioo_ae_eq_Ioc
      · exact ((continuous_const.mul hg).integrableOn_Icc (a := -π) (b := π)).mono_set
          Ioc_subset_Icc_self
      · exact Eventually.of_forall fun θ => mul_nonneg hWs (hg0 θ)
    rw [hI _ hcm fun θ => h0 _ (hsub (hin θ)), hint,
      hI (fun _ => f 0) continuous_const fun _ => h0 0 (mem_ball_self (hs0.trans hsr))]
    congr 2
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have hout : ∀ θ, circleMap 0 s θ ∉ ball (0 : ℂ) ρ := fun θ => by
      rw [mem_ball_zero_iff, hn]; exact hsρ
    simp only [indicator_of_notMem (hout _)]

/-- The weight. -/
def wt (t : ℝ) : ℝ := (1 - t ^ 2)⁻¹

theorem wt_cont {r : ℝ} (hr : r ≤ 1) : ContinuousOn wt (Ico 0 r) := by
  refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
  have h1 := ht.1; have h2 := ht.2
  nlinarith

theorem wt_nonneg {r : ℝ} (hr : r ≤ 1) {t : ℝ} (ht : t ∈ Ico 0 r) : 0 ≤ wt t := by
  have h1 := ht.1; have h2 := ht.2
  have : 0 < 1 - t ^ 2 := by nlinarith
  rw [wt]; positivity

/-- The weighted area. -/
def mass (s : Set ℂ) : ℝ≥0∞ := ∫⁻ x in s, ENNReal.ofReal (wt ‖x‖)

/-- Averages of Poisson integrals are averages over the circle. -/
theorem lintegral_pois {r ρ : ℝ} (h0ρ : 0 < ρ) (hρ : ρ < r) (hr : r < 1) {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere 0 |r|)) (hg0 : ∀ z ∈ sphere (0 : ℂ) |r|, 0 ≤ g z) :
    ∫⁻ x in ball (0 : ℂ) ρ, ENNReal.ofReal (wt ‖x‖ * pois r g x) =
      mass (ball 0 ρ) * ENNReal.ofReal (circleAverage g 0 r) := by
  have hp : ∀ x ∈ ball (0 : ℂ) r, 0 ≤ pois r g x := fun x hx => by
    have hx' : ‖x‖ < r := by simpa using hx
    have := pois_mono hx' (continuousOn_const (c := (0 : ℝ))) hg hg0
    rwa [pois_const hx'] at this
  rw [lintegral_radial hρ.le (pois_harmonic hg) hp (wt_cont hr.le) fun t ht => wt_nonneg hr.le ht,
    mass, ← lintegral_mul_const _ (by unfold wt; fun_prop), pois_zero (h0ρ.trans hρ)]
  refine setLIntegral_congr_fun isOpen_ball.measurableSet fun x hx => ?_
  have hx' : ‖x‖ < r := (mem_ball_zero_iff.1 hx).trans hρ
  rw [ENNReal.ofReal_mul (wt_nonneg hr.le ⟨norm_nonneg x, hx'⟩)]

theorem mass_lt_top {ρ : ℝ} (hρ : ρ < 1) : mass (ball 0 ρ) < ∞ := by
  refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (wt |ρ|))
    isOpen_ball.measurableSet fun x hx => ENNReal.ofReal_le_ofReal ?_).trans_lt ?_
  · have hx' : ‖x‖ < ρ := by simpa using hx
    have h0 := norm_nonneg x
    rw [abs_of_pos (h0.trans_lt hx'), wt, wt]
    have : 0 < 1 - ρ ^ 2 := by nlinarith
    apply inv_anti₀ this; nlinarith
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

end CriticalFK.P25.Disc
