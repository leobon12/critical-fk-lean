import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! Analytic lemmas: convergence of positive parts, and `s⁻²` as a Laplace transform. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P751

/-- If the masses converge, the positive parts of the differences vanish. -/
theorem tendsto_lintegral_tsub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ≥0∞} {g : X → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ)
    (hg : AEMeasurable g μ) (hfin : ∫⁻ x, g x ∂μ ≠ ⊤)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hint : Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 (∫⁻ x, g x ∂μ))) :
    Tendsto (fun n => ∫⁻ x, (f n x - g x) ∂μ) atTop (𝓝 0) := by
  have hmin : Tendsto (fun n => ∫⁻ x, min (f n x) (g x) ∂μ) atTop (𝓝 (∫⁻ x, g x ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' g (fun n => (hf n).min hg)
      (fun n => .of_forall fun x => min_le_right _ _) hfin ?_
    filter_upwards [hlim] with x hx
    simpa only [min_self] using hx.min (tendsto_const_nhds (x := g x))
  have he (n : ℕ) : ∫⁻ x, (f n x - g x) ∂μ =
      (∫⁻ x, f n x ∂μ) - ∫⁻ x, min (f n x) (g x) ∂μ := by
    rw [← lintegral_sub' ((hf n).min hg)
      ((lintegral_mono fun x => min_le_right _ _).trans_lt hfin.lt_top).ne
      (.of_forall fun x => min_le_left _ _)]
    refine lintegral_congr fun x => ?_
    rcases le_total (f n x) (g x) with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, tsub_self]
    · rw [min_eq_right h]
  simp only [he]
  have := ENNReal.Tendsto.sub hint hmin (.inl hfin)
  simpa only [tsub_self] using this

/-- Domination by a sequence whose masses converge. -/
theorem tendsto_lintegral_of_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : ℕ → X → ℝ≥0∞} {u₀ v₀ : X → ℝ≥0∞} (hu : ∀ n, AEMeasurable (u n) μ)
    (hu₀ : AEMeasurable u₀ μ)
    (hv : ∀ n, AEMeasurable (v n) μ) (hv₀ : AEMeasurable v₀ μ)
    (hfin : ∫⁻ x, v₀ x ∂μ ≠ ⊤) (hle : ∀ n x, u n x ≤ v n x)
    (hlu : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (u₀ x)))
    (hlv : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (v₀ x)))
    (hint : Tendsto (fun n => ∫⁻ x, v n x ∂μ) atTop (𝓝 (∫⁻ x, v₀ x ∂μ))) :
    Tendsto (fun n => ∫⁻ x, u n x ∂μ) atTop (𝓝 (∫⁻ x, u₀ x ∂μ)) := by
  have hle₀ : ∀ᵐ x ∂μ, u₀ x ≤ v₀ x := by
    filter_upwards [hlu, hlv] with x h1 h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => hle n x
  have hmin : Tendsto (fun n => ∫⁻ x, min (u n x) (v₀ x) ∂μ) atTop (𝓝 (∫⁻ x, u₀ x ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' v₀ (fun n => (hu n).min hv₀)
      (fun n => .of_forall fun x => min_le_right _ _) hfin ?_
    filter_upwards [hlu, hle₀] with x hx hl
    simpa only [min_eq_left hl] using hx.min (tendsto_const_nhds (x := v₀ x))
  have hsub := tendsto_lintegral_tsub hv hv₀ hfin hlv hint
  have hup := hmin.add hsub
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hmin hup
    (fun n => lintegral_mono fun x => min_le_left _ _) fun n => ?_
  change ∫⁻ x, u n x ∂μ ≤ ∫⁻ x, min (u n x) (v₀ x) ∂μ + ∫⁻ x, (v n x - v₀ x) ∂μ
  rw [← lintegral_add_left' ((hu n).min hv₀)]
  refine lintegral_mono fun x => ?_
  rcases le_total (u n x) (v₀ x) with h | h
  · rw [min_eq_left h]; exact le_self_add
  · rw [min_eq_right h]
    exact (hle n x).trans le_add_tsub

/-- `1/s² = ∫ r exp(-r s) dr`. -/
theorem laplace_sq {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (1 / s ^ 2) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(r * s))) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := s) (by norm_num) hs
  have he : ∀ r : ℝ, r ^ ((2 : ℝ) - 1) * Real.exp (-(s * r)) = r * Real.exp (-(r * s)) := by
    intro r
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm s r]
  simp only [he] at h
  have hG : (1 / s) ^ (2 : ℝ) * Real.Gamma 2 = 1 / s ^ 2 := by
    rw [Real.Gamma_two, mul_one, Real.rpow_two, div_pow, one_pow]
  rw [hG] at h
  rw [← h, ofReal_integral_eq_lintegral_ofReal]
  · by_contra hn
    rw [integral_undef hn] at h
    exact (by positivity : (0 : ℝ) < 1 / s ^ 2).ne h
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
    exact mul_nonneg (le_of_lt hr) (Real.exp_pos _).le

/-- The arithmetic-geometric inequality in `[0,∞]`. -/
theorem mul_le_half_sq (a b : ℝ≥0∞) : a * b ≤ (a * a + b * b) / 2 := by
  rw [ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)]
  rcases le_total a b with h | h
  · obtain ⟨c, rfl⟩ := exists_add_of_le h
    calc a * (a + c) * 2 ≤ a * (a + c) * 2 + c * c := le_self_add
      _ = _ := by ring
  · obtain ⟨c, rfl⟩ := exists_add_of_le h
    calc (b + c) * b * 2 ≤ (b + c) * b * 2 + c * c := le_self_add
      _ = _ := by ring

end CriticalFK.P751
