import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic

/-! P1836: extraction. U is a random total weight, A m the weight of the loops above the level m, S m the limit of A m. If the mean share of
the loops below the level m is small, uniformly in the stage, then along a subsequence the inverse of U converges to the inverse of the
finite positive total lim S m, almost surely. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P1836

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Borel–Cantelli; no measurability is needed. -/
theorem small_of_bounds {X : ℕ → Ω → ℝ} (h : ∀ n, μ {ω | (1 / 2 : ℝ) ^ n ≤ |X n ω|} ≤ (1 / 2 : ℝ≥0∞) ^ n) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  have h3 : μ (limsup (fun n => {ω | (1 / 2 : ℝ) ^ n ≤ |X n ω|}) atTop) = 0 := by
    refine measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h))
    rw [ENNReal.tsum_geometric]; norm_num
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with ω hω
  rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
  refine squeeze_zero_norm' (hω.mono fun n hn => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  exact (not_le.1 hn).le

theorem half_pow (n : ℕ) : ENNReal.ofReal ((1 / 2 : ℝ) ^ n) = (1 / 2 : ℝ≥0∞) ^ n := by
  rw [ENNReal.ofReal_pow (by norm_num)]
  congr 1
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

variable [IsProbabilityMeasure μ] {A : ℕ → ℕ → Ω → ℝ} {U S : ℕ → Ω → ℝ} {τ : ℕ → ℝ}

/-- The share of the loops below the level m. -/
def rest (A : ℕ → ℕ → Ω → ℝ) (U : ℕ → Ω → ℝ) (m j : ℕ) (ω : Ω) : ℝ := 1 - A m j ω / U j ω

theorem extract (hA : ∀ m j, Measurable (A m j)) (hU : ∀ j, Measurable (U j)) (h0 : ∀ m j ω, 0 ≤ A m j ω ∧ A m j ω ≤ U j ω)
    (hS : ∀ᵐ ω ∂μ, ∀ m, Tendsto (fun j => A m j ω) atTop (𝓝 (S m ω))) (hm : ∀ᵐ ω ∂μ, Monotone fun m => S m ω)
    (hp : ∀ᵐ ω ∂μ, ∃ m, 0 < S m ω) (hT : ∀ m, Tendsto (fun j => ∫ ω, rest A U m j ω ∂μ) atTop (𝓝 (τ m)))
    (hτ : Tendsto τ atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂μ, ∃ s : ℝ, 0 < s ∧ Tendsto (fun m => S m ω) atTop (𝓝 s) ∧
      Tendsto (fun j => (U (φ j) ω)⁻¹) atTop (𝓝 s⁻¹) := by
  have hR (m j) : Measurable (rest A U m j) := measurable_const.sub ((hA m j).div (hU j))
  have hR0 (m j ω) : 0 ≤ rest A U m j ω ∧ rest A U m j ω ≤ 1 := by
    have h1 := h0 m j ω
    have hu : 0 ≤ U j ω := h1.1.trans h1.2
    exact ⟨sub_nonneg.2 (div_le_one_of_le₀ h1.2 hu), sub_le_self _ (div_nonneg h1.1 hu)⟩
  have hRi (m j) : Integrable (rest A U m j) μ := Integrable.of_bound (hR m j).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hR0 m j ω).1]; exact (hR0 m j ω).2)
  -- levels
  have hq (n : ℕ) : (0 : ℝ) < (1 / 2) ^ n := by positivity
  obtain ⟨m, hmm, hmτ⟩ := extraction_forall_of_eventually (P := fun n k => τ k < (1 / 2 : ℝ) ^ n * (1 / 2) ^ n)
    fun n => hτ.eventually (gt_mem_nhds (mul_pos (hq n) (hq n)))
  -- stages
  have e1 (n : ℕ) : ∀ᶠ j in atTop, μ {ω | (1 / 2 : ℝ) ^ n ≤ |A (m n) j ω - S (m n) ω|} ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    have h1 := tendstoInMeasure_of_tendsto_ae (μ := μ) (f := fun j => A (m n) j) (g := S (m n))
      (fun j => (hA (m n) j).aestronglyMeasurable) (hS.mono fun ω h => h (m n))
    have h2 := (tendstoInMeasure_iff_norm.1 h1) ((1 / 2 : ℝ) ^ n) (hq n)
    refine (h2.eventually (gt_mem_nhds (ENNReal.pow_pos (by simp) n : (0 : ℝ≥0∞) < (1 / 2) ^ n))).mono fun j hj => ?_
    simpa only [Real.norm_eq_abs] using hj.le
  have e2 (n : ℕ) : ∀ᶠ j in atTop, μ {ω | (1 / 2 : ℝ) ^ n ≤ |rest A U (m n) j ω|} ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    refine ((hT (m n)).eventually (gt_mem_nhds (hmτ n))).mono fun j hj => ?_
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Eventually.of_forall fun ω => (hR0 (m n) j ω).1) (hRi (m n) j) ((1 / 2 : ℝ) ^ n)
    have h2 : μ.real {ω | (1 / 2 : ℝ) ^ n ≤ rest A U (m n) j ω} ≤ (1 / 2 : ℝ) ^ n :=
      le_of_mul_le_mul_left (h1.trans hj.le) (hq n)
    rw [← half_pow]
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hq n).le).2 ?_
    refine le_trans (le_of_eq ?_) h2
    change (μ _).toReal = (μ _).toReal
    congr 2
    ext ω
    simp only [mem_ofPred_eq, abs_of_nonneg (hR0 (m n) j ω).1]
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_eventually fun n => (e1 n).and (e2 n)
  have a1 := small_of_bounds fun n => (hφ' n).1
  have a2 := small_of_bounds fun n => (hφ' n).2
  -- the total is finite
  let L : ℕ → Ω → ℝ≥0∞ := fun k ω => liminf (fun n => ENNReal.ofReal (rest A U k (φ n) ω)) atTop
  have hLm (k) : Measurable (L k) := Measurable.liminf fun n => (hR k (φ n)).ennreal_ofReal
  have hL (k) : ∫⁻ ω, L k ω ∂μ ≤ ENNReal.ofReal (τ k) := by
    refine (lintegral_liminf_le fun n => (hR k (φ n)).ennreal_ofReal).trans ?_
    have h1 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (rest A U k (φ n) ω) ∂μ) atTop (𝓝 (ENNReal.ofReal (τ k))) := by
      refine (((ENNReal.continuous_ofReal.tendsto _).comp (hT k)).comp hφ.tendsto_atTop).congr fun n => ?_
      exact ofReal_integral_eq_lintegral_ofReal (hRi k (φ n)) (Eventually.of_forall fun ω => (hR0 k (φ n) ω).1)
    exact h1.liminf_eq.le
  have hbad : μ {ω | ∀ k, 1 ≤ L k ω} = 0 := by
    refine le_antisymm (ge_of_tendsto' (f := fun k => ENNReal.ofReal (τ k)) (x := atTop) ?_ fun k => ?_) bot_le
    · have h1 := (ENNReal.continuous_ofReal.tendsto _).comp hτ
      rw [ENNReal.ofReal_zero] at h1; exact h1
    · have h1 := mul_meas_ge_le_lintegral (μ := μ) (hLm k) 1
      rw [one_mul] at h1
      exact (measure_mono (fun ω (h : ∀ k, 1 ≤ L k ω) => h k)).trans (h1.trans (hL k))
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [a1, a2, hS, hm, hp, measure_eq_zero_iff_ae_notMem.1 hbad] with ω b1 b2 b3 b4 ⟨k0, b5⟩ b6
  have c1 : Tendsto (fun n => A (m n) (φ n) ω / U (φ n) ω) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub b2
    simpa [rest] using this
  have hmt := hmm.tendsto_atTop
  have hUn : ∀ᶠ n in atTop, U (φ n) ω ≠ 0 := (c1.eventually_ne one_ne_zero).mono fun n h h0 => h (by rw [h0, div_zero])
  rcases tendsto_atTop_of_monotone b4 with hinf | ⟨s, hs⟩
  · -- the total is infinite: every level has share zero in the limit
    exfalso
    have c2 : Tendsto (fun n => A (m n) (φ n) ω) atTop atTop := by
      have := tendsto_atTop_add_right_of_le' (f := fun n => S (m n) ω) (g := fun n => A (m n) (φ n) ω - S (m n) ω) atTop (-1)
        (hinf.comp hmt) ((b1.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).mono fun _ h => h.le)
      simpa using this
    have c3 : Tendsto (fun n => (U (φ n) ω)⁻¹) atTop (𝓝 0) := by
      have := c1.mul c2.inv_tendsto_atTop
      rw [one_mul] at this
      refine this.congr' ?_
      filter_upwards [c2.eventually_gt_atTop 0] with n hn
      simp only [Pi.inv_apply]; field_simp
    refine b6 fun k => ?_
    have c4 : Tendsto (fun n => rest A U k (φ n) ω) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub (((b3 k).comp hφ.tendsto_atTop).mul c3)
      simpa [rest, div_eq_mul_inv] using this
    have c5 := (ENNReal.continuous_ofReal.tendsto _).comp c4
    rw [ENNReal.ofReal_one] at c5
    exact c5.liminf_eq.ge
  · have hs0 : 0 < s := b5.trans_le (b4.ge_of_tendsto hs k0)
    refine ⟨s, hs0, hs, ?_⟩
    have c2 : Tendsto (fun n => A (m n) (φ n) ω) atTop (𝓝 s) := by
      have := b1.add (hs.comp hmt)
      simpa using this
    have := c1.mul (c2.inv₀ hs0.ne')
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [c2.eventually_ne hs0.ne'] with n hn
    field_simp

end CriticalFK.P1836
