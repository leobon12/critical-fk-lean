import CriticalFK.P200StripBands

/-! P213: many separated bands of the strip fail together with exponentially small probability
(from E6.3 and the Cauchy–Schwarz inequality). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P213
open IGBlueprint CriticalFK.P07

/-- The constant of the exponential bound. -/
def bandRate : ℝ := Real.log 2 / 4

theorem bandRate_pos : 0 < bandRate := div_pos (Real.log_pos one_lt_two) (by norm_num)

theorem bands_fail {w : ℝ} (hw : 0 < w) : ∃ g : ℝ, 0 < g ∧ ∀ (m : ℕ) (a : Fin m → ℝ), SeparatedBands w g a →
    ∀ S : (i : Fin m) → Set (Fld (band w (a i))), (∀ i, MeasurableSet (S i)) →
      (∀ i, stripLaw {h | restrictField (band w (a i)) h ∈ S i} ≤ 1 / 2) →
      stripLaw {h | ∀ i, restrictField (band w (a i)) h ∈ S i} ≤ ENNReal.ofReal (Real.exp (-bandRate * m)) := by
  obtain ⟨C, hC, g₀, hg₀, H⟩ := P200.E6_3_of w hw
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨g, hgg, hgC⟩ : ∃ g ≥ g₀, C * Real.exp (-2 * g) ≤ Real.log 2 / 2 := by
    have h1 : Tendsto (fun g : ℝ => C * Real.exp (-2 * g)) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).const_mul C
    rw [mul_zero] at h1
    obtain ⟨g, h2, h3⟩ := ((eventually_ge_atTop g₀).and (h1.eventually (ge_mem_nhds (half_pos hlog)))).exists
    exact ⟨g, h2, h3⟩
  refine ⟨g, hg₀.trans_le hgg, fun m a ha S hS hP => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨q, hq, hj, hq2⟩ := H m hm g hgg a ha
  have hSm : MeasurableSet (univ.pi S) := MeasurableSet.univ_pi hS
  have e1 : stripLaw {h | ∀ i, restrictField (band w (a i)) h ∈ S i} = jointLaw w a (univ.pi S) := by
    rw [jointLaw, Measure.map_apply (measurable_joint_restriction w a) hSm]
    congr 1; ext h; simp
  have e2 : productLaw w a (univ.pi S) ≤ (1 / 2) ^ m := by
    rw [productLaw, Measure.pi_pi]
    calc _ ≤ ∏ _i : Fin m, (1 / 2 : ℝ≥0∞) := Finset.prod_le_prod fun i _ => by
          rw [Measure.map_apply (measurable_band_restriction w (a i)) (hS i)]; exact hP i
      _ = _ := by simp
  have e3 : jointLaw w a (univ.pi S) = ∫⁻ x, (univ.pi S).indicator 1 x * q x ∂productLaw w a := by
    rw [hj, withDensity_apply _ hSm, ← lintegral_indicator hSm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ univ.pi S <;> simp only [indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true,
      Pi.one_apply, one_mul, zero_mul]
  have cs := ENNReal.lintegral_mul_le_Lp_mul_Lq (productLaw w a) Real.HolderConjugate.two_two
    (f := (univ.pi S).indicator 1) (g := q) ((measurable_one.indicator hSm).aemeasurable) hq.aemeasurable
  have e4 : ∫⁻ x, ((univ.pi S).indicator (1 : ((i : Fin m) → Fld (band w (a i))) → ℝ≥0∞) x) ^ (2 : ℝ) ∂productLaw w a ≤ (1 / 2) ^ m := by
    refine le_trans (le_of_eq ?_) e2
    rw [← lintegral_indicator_one hSm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ univ.pi S <;> simp [indicator_of_mem, indicator_of_notMem, hx]
  have e5 : ∫⁻ x, q x ^ (2 : ℝ) ∂productLaw w a ≤ ENNReal.ofReal (Real.exp (C * m * Real.exp (-2 * g))) := by
    simpa only [ENNReal.rpow_ofNat] using hq2
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [e1, e3]
  refine cs.trans ((mul_le_mul' (ENNReal.rpow_le_rpow e4 h12) (ENNReal.rpow_le_rpow e5 h12)).trans ?_)
  have e6 : ((1 / 2 : ℝ≥0∞)) ^ m = ENNReal.ofReal (Real.exp (-Real.log 2 * m)) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos two_pos]
    simp
  rw [e6, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hm' : (0 : ℝ) ≤ m := m.cast_nonneg
  have := mul_le_mul_of_nonneg_left hgC hm'
  unfold bandRate
  nlinarith

end CriticalFK.P213
