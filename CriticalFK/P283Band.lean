import CriticalFK.P98Bounds
import CriticalFK.P98Values
import CriticalFK.P283Area
import CriticalFK.P98Limit
import CriticalFK.P97Whitney
import CriticalFK.P283Perim

/-! P283: the moment of order 3/4 of every unit band of the lateral boundary measure, uniformly near the critical value. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P283
open CriticalFK.S04 (drift stripNoiseLaw StripNoise) 
open CriticalFK.P98
open MoT.S04C1 (wt bd)

/-- Radial paths which are not too low on the unit interval. -/
def high (m : ℕ) : Set TwoSided := ⋂ q : ℚ, {b | (q : ℝ) ∈ Icc (0 : ℝ) 1 → -(m : ℝ) ≤ hat 2 0 b q}

theorem measurableSet_high (m : ℕ) : MeasurableSet (high m) := by
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ) ∈ Icc (0 : ℝ) 1
  · simp only [hq, true_imp_iff]
    exact measurableSet_le measurable_const ((measurable_hat 2 0).comp (measurable_id.prodMk measurable_const))
  · simp only [hq, false_imp_iff]
    exact MeasurableSet.univ

theorem high_all {m : ℕ} {b : TwoSided} (hb : Continuous (hat 2 0 b)) (h : b ∈ high m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    -(m : ℝ) ≤ hat 2 0 b t := by
  have hcl : IsClosed {t : ℝ | -(m : ℝ) ≤ hat 2 0 b t} := isClosed_le continuous_const hb
  have h1 : Ioo (0 : ℝ) 1 ⊆ {t : ℝ | -(m : ℝ) ≤ hat 2 0 b t} := by
    have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
    refine (hd.open_subset_closure_inter isOpen_Ioo).trans (closure_minimal ?_ hcl)
    rintro _ ⟨hq, q, rfl⟩
    exact mem_iInter.1 h q ⟨hq.1.le, hq.2.le⟩
  have h2 := closure_minimal h1 hcl
  rw [closure_Ioo zero_ne_one] at h2
  exact h2 ht

theorem exists_high : ∃ m : ℕ, twoSided (high m) ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 : ∀ m, stripNoiseLaw (Prod.fst ⁻¹' high m) = 0 := fun m =>
    Measure.quasiMeasurePreserving_fst.preimage_null (hc m)
  have h1 : ∀ᵐ ω ∂stripNoiseLaw, ω ∈ ⋃ m, (Prod.fst ⁻¹' high m : Set StripNoise) := by
    filter_upwards [hat_continuous] with ω hω
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) (hω 0).continuousOn
    obtain ⟨M, hM⟩ := exists_nat_ge B
    exact mem_iUnion.2 ⟨M, mem_iInter.2 fun q hq => (abs_le.1 ((hB _ hq).trans hM)).1⟩
  have h2 : ∀ᵐ ω ∂stripNoiseLaw, ω ∉ ⋃ m, (Prod.fst ⁻¹' high m : Set StripNoise) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null h0)
  obtain ⟨ω, h3, h4⟩ := (h1.and h2).exists
  exact h4 h3

theorem band_low {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hd : drift γ ≤ 1) {m : ℕ} {ω : StripNoise} (hc : Continuous (hat 2 0 ω.1))
    (h : ω.1 ∈ high m) {x : ℝ} (hx : x ∈ bd ℝ 0) :
    ENNReal.ofReal (Real.exp (-(m + 1 : ℝ))) ≤ wt (drift γ) (γ / 2) ω.1 x := by
  have h1 := band_log' hx
  have ht : Real.log ‖x‖ ∈ Icc (0 : ℝ) 1 := ⟨h1.1, by linarith [h1.2]⟩
  have h2 := high_all hc h ht
  have h3 := (abs_le.1 (hat_lip (drift γ) ω.1 (Real.log ‖x‖))).1
  have h4 : |drift γ| * |Real.log ‖x‖| ≤ 1 := by
    rw [abs_of_nonneg (P90.drift_pos hγ).le, abs_of_nonneg ht.1]
    exact (mul_le_mul hd ht.2 ht.1 zero_le_one).trans (one_mul _).le
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h5 : -((m : ℝ) + 1) ≤ hat 2 (drift γ) ω.1 (Real.log ‖x‖) := by linarith
  have h6 : hat 2 (drift γ) ω.1 (Real.log ‖x‖) ≤ 0 := hat_nonpos 2 _ _ _
  nlinarith [hγ.1, hγ.2]

theorem band_zero {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hd : drift γ ≤ 1) {q : ℝ} (hq : 0 < q) (m : ℕ) :
    twoSided (high m) * ∫⁻ Y, latB γ Y (bd ℝ 0) ^ q ∂latLaw ≤
      ENNReal.ofReal (Real.exp (m + 1)) ^ q * ∫⁻ ω, S04.shapePerimeter γ ω ^ q ∂stripNoiseLaw := by
  have hm := measurableSet_high m
  have mb : Measurable fun Y : HField => latB γ Y (bd ℝ 0) ^ q := (measurable_latB γ (meas_bd ℝ 0)).pow_const q
  have mi : Measurable ((high m).indicator (1 : TwoSided → ℝ≥0∞)) := measurable_one.indicator hm
  calc _ = ∫⁻ ω, (high m).indicator (1 : TwoSided → ℝ≥0∞) ω.1 * latB γ ω.2 (bd ℝ 0) ^ q ∂stripNoiseLaw := by
        have e := lintegral_prod_mul (μ := twoSided) (ν := latLaw) mi.aemeasurable mb.aemeasurable
        rw [lintegral_indicator_one hm] at e
        exact e.symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (m + 1)) ^ q * S04.shapePerimeter γ ω ^ q ∂stripNoiseLaw := by
        refine lintegral_mono_ae ?_
        filter_upwards [len_wt hγ, hat_continuous] with ω h1 h2
        by_cases hω : ω.1 ∈ high m
        · rw [indicator_of_mem hω, Pi.one_apply, one_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
          refine ENNReal.rpow_le_rpow ?_ hq.le
          have h3 : ENNReal.ofReal (Real.exp (-(m + 1 : ℝ))) * latB γ ω.2 (bd ℝ 0) ≤ S04.shapePerimeter γ ω := by
            rw [P98.perimeter_eq, lenI_lt hγ.2.ne, h1 univ MeasurableSet.univ, ← setLIntegral_const]
            exact (setLIntegral_mono' (meas_bd ℝ 0) fun x hx => band_low hγ hd (h2 0) hω hx).trans
              (lintegral_mono_set (subset_univ _))
          calc latB γ ω.2 (bd ℝ 0) = ENNReal.ofReal (Real.exp (m + 1)) *
                (ENNReal.ofReal (Real.exp (-(m + 1 : ℝ))) * latB γ ω.2 (bd ℝ 0)) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
                  ENNReal.ofReal_one, one_mul]
            _ ≤ _ := by gcongr
        · rw [indicator_of_notMem hω, zero_mul]; exact bot_le
    _ = _ := lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top).ne

theorem band_move {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    ∫⁻ Y, latB γ Y (bd ℝ x) ^ q ∂latLaw ≤ ∫⁻ Y, latB γ Y (bd ℝ 0) ^ q ∂latLaw := by
  refine (S03A6B.inv_le (S03F3.symm_half.1 _ (Real.exp_pos (0 - x))) _).trans (lintegral_mono_ae ?_)
  filter_upwards [lat_edge_good_ae hγ] with Y hY
  refine ENNReal.rpow_le_rpow (mul_le_mul_right (lat_edge_le hγ (Real.exp_pos _) hY (meas_bd ℝ x) (P98.bd_ne x)
    fun z hz => ?_) _) hq.le
  refine dil_band hz ?_
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **The bands of the length**, near the critical value. -/
theorem latB_band (hC : S04.U4_2_local_chaos) : ∃ γ₀ : ℝ, γ₀ ∈ Ico (1 : ℝ) 2 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ γ ∈ Ioo γ₀ 2, ∀ x, ∫⁻ Y, latB γ Y (bd ℝ x) ^ (3 / 4 : ℝ) ∂latLaw ≤ C := by
  obtain ⟨C, hCt, h1⟩ := perimeter_moment (U4_2_untilted_limit_of hC P97.U4_2_whitney_of) (area_moment (by norm_num) (by norm_num))
  obtain ⟨m, hm⟩ := exists_high
  have h2 := h1.and ((drift_tendsto.eventually_lt_const (u := 1) one_pos).and (Ioo_near (γ₀ := 1) (by norm_num)))
  obtain ⟨g, hg, h3⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (1 : ℝ) < 2 by norm_num)).1 h2
  have hmi : (twoSided (high m))⁻¹ < ⊤ := ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hm)
  have hE : ENNReal.ofReal (Real.exp (m + 1)) ^ (3 / 4 : ℝ) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  refine ⟨max g 1, ⟨le_max_right _ _, max_lt hg (by norm_num)⟩, _, ENNReal.mul_lt_top hmi (ENNReal.mul_lt_top hE hCt), fun γ hγ x => ?_⟩
  obtain ⟨h4, h5, h6⟩ := h3 ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨one_pos.trans h6.1, hγ.2⟩
  refine (band_move hγ' (by norm_num) x).trans ?_
  rw [← ENNReal.mul_le_iff_le_inv hm (measure_ne_top _ _)]
  exact (band_zero hγ' h5.le (by norm_num) m).trans (by gcongr)

end CriticalFK.P283
