import CriticalFK.P280Rule
import CriticalFK.P280Moment
import CriticalFK.P88Cov
import CriticalFK.P87Critical

/-! P280, 3: at `γ = 2` the length of every unit band of the lateral field has a moment of order 1/2, with one bound; so the lengths of the bead
of weight 3 have a moment of order 1/2. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P280
open CriticalFK.S41
open MoT.S04C1 (wt bd)

theorem near_two : Near 2 := ⟨by rw [Real.sqrt_lt' two_pos]; norm_num, le_rfl⟩

theorem aem_nu (γ : ℝ) : AEMeasurable (nu γ) lat := (measurable_lenM γ).comp_aemeasurable (S04C1.aem_lat γ)

theorem meas_bd (x : ℝ) : MeasurableSet (bd ℝ x) := (isClosed_Icc.preimage continuous_norm).measurableSet

/-- The perimeter of the critical disk as an integral over the lateral field. -/
theorem perimeter_wt : ∀ᵐ ω ∂noise, ENNReal.ofReal (S04.boundaryScale 2) * S04.shapePerimeter 2 ω = ∫⁻ x, wt 0 1 ω.1 x ∂nu 2 ω.2 := by
  filter_upwards [P98.hlf_lat, sample_ae near_two] with ω h1 h2
  have h3 := h2.2.add _ (S04C1.u_cont 0 0 h2.1)
  have e : P98.hlf 2 ω = latField 2 ω.2 + regular hWin fun z => 0 + hat 2 0 ω.1 (Real.log ‖z‖) := by
    rw [h1 2, P98.drift_two]; simp only [zero_add]
  rw [← e] at h3
  have h4 : ENNReal.ofReal (S04.boundaryScale 2) * S04.shapePerimeter 2 ω = lenM 2 (P98.hlf 2 ω) univ := by
    rw [P98.perimeter_eq]; rfl
  rw [h4, h3, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lintegral_congr fun x => ?_
  rw [wt, zero_add, Complex.norm_real, show (2 : ℝ) / 2 = 1 by norm_num]

/-- Paths which are not low on the unit interval. -/
def high (M : ℕ) : Set TwoSided := {b | ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) 1 → -(M : ℝ) ≤ hat 2 0 b q}

theorem meas_high (M : ℕ) : MeasurableSet (high M) := by
  have e : high M = ⋂ q : ℚ, {b | (q : ℝ) ∈ Icc (0 : ℝ) 1 → -(M : ℝ) ≤ hat 2 0 b q} := by ext b; simp [high]
  rw [e]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ) ∈ Icc (0 : ℝ) 1
  · simp only [hq, true_imp_iff]
    exact measurableSet_le measurable_const ((measurable_hat 2 0).comp (measurable_id.prodMk measurable_const))
  · simp only [hq, false_imp_iff]; exact MeasurableSet.univ

theorem high_all {M : ℕ} {b : TwoSided} (hb : S06O2.GoodTwo b) (h : b ∈ high M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    -(M : ℝ) ≤ hat 2 0 b t := by
  have hc : Continuous (hat 2 0 b) := (SRO3.hat_good zero_le_two 0 hb).1
  have hcl : IsClosed {t : ℝ | -(M : ℝ) ≤ hat 2 0 b t} := isClosed_le continuous_const hc
  have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have h1 : Ioo (0 : ℝ) 1 ⊆ {t : ℝ | -(M : ℝ) ≤ hat 2 0 b t} := by
    refine (hd.open_subset_closure_inter isOpen_Ioo).trans (hcl.closure_subset_iff.2 ?_)
    rintro _ ⟨h1, q, rfl⟩
    exact h q (Ioo_subset_Icc_self h1)
  have h2 := hcl.closure_subset_iff.2 h1
  rw [closure_Ioo (by norm_num)] at h2
  exact h2 ht

theorem good_two : ∀ᵐ b ∂twoSided, S06O2.GoodTwo b := S06O2.ae_goodTwo

theorem exists_high : ∃ M : ℕ, twoSided (high M) ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 := measure_iUnion_null hc
  have h1 : ∀ᵐ b ∂twoSided, b ∈ ⋃ M, high M := by
    filter_upwards [good_two] with b hb
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) (SRO3.hat_good zero_le_two 0 hb).1.continuousOn
    obtain ⟨M, hM⟩ := exists_nat_ge B
    refine mem_iUnion.2 ⟨M, fun q hq => ?_⟩
    have := (abs_le.1 ((Real.norm_eq_abs _).symm.le.trans (hB q hq))).1
    linarith
  have h2 : twoSided univ = 0 := by
    refine le_antisymm ?_ bot_le
    calc twoSided univ ≤ twoSided ((⋃ M, high M) ∪ (⋃ M, high M)ᶜ) := by rw [union_compl_self]
      _ ≤ _ := (measure_union_le _ _).trans (by rw [h0, zero_add]; exact (ae_iff.1 h1).le)
  rw [measure_univ] at h2
  exact one_ne_zero h2

theorem band_zero : ∫⁻ Y, nu 2 Y (bd ℝ 0) ^ (1 / 2 : ℝ) ∂lat < ⊤ := by
  obtain ⟨M, hM⟩ := exists_high
  have hq : (0 : ℝ) ≤ 1 / 2 := by norm_num
  set e := ENNReal.ofReal (Real.exp (-(M : ℝ))) with he
  have he0 : e ^ (1 / 2 : ℝ) ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)) ENNReal.ofReal_ne_top).ne'
  have hn : AEMeasurable (fun Y => nu 2 Y (bd ℝ 0) ^ (1 / 2 : ℝ)) lat :=
    ((Measure.measurable_coe (meas_bd 0)).comp_aemeasurable (aem_nu 2)).pow_const _
  have hfin : ∫⁻ ω, (ENNReal.ofReal (S04.boundaryScale 2) * S04.shapePerimeter 2 ω) ^ (1 / 2 : ℝ) ∂noise < ⊤ := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq ENNReal.ofReal_ne_top).ne]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq ENNReal.ofReal_ne_top) perimeter_half
  have key : twoSided (high M) * (e ^ (1 / 2 : ℝ) * ∫⁻ Y, nu 2 Y (bd ℝ 0) ^ (1 / 2 : ℝ) ∂lat) ≤
      ∫⁻ ω, (ENNReal.ofReal (S04.boundaryScale 2) * S04.shapePerimeter 2 ω) ^ (1 / 2 : ℝ) ∂noise := by
    have h1 := lintegral_prod_mul (μ := twoSided) (ν := lat) ((measurable_one (α := ℝ≥0∞)).indicator (meas_high M)).aemeasurable
      (hn.const_mul (e ^ (1 / 2 : ℝ)))
    rw [lintegral_indicator_one (meas_high M), lintegral_const_mul'' _ hn] at h1
    rw [← h1]
    refine lintegral_mono_ae (μ := twoSided.prod lat) ?_
    filter_upwards [perimeter_wt, sample_ae near_two] with ω h2 h3
    by_cases hb : ω.1 ∈ high M
    · rw [indicator_of_mem hb, Pi.one_apply, one_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hq, h2]
      refine ENNReal.rpow_le_rpow ?_ hq
      calc e * nu 2 ω.2 (bd ℝ 0) = ∫⁻ _ in bd ℝ 0, e ∂nu 2 ω.2 := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in bd ℝ 0, wt 0 1 ω.1 x ∂nu 2 ω.2 := by
            refine setLIntegral_mono' (meas_bd 0) fun x hx => ?_
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have hx' : ‖x‖ ∈ Icc (Real.exp 0) (Real.exp (0 + 1)) := hx
            have h0 : 0 < ‖x‖ := (Real.exp_pos _).trans_le hx'.1
            have := high_all h3.1 hb (t := Real.log ‖x‖)
              ⟨(Real.le_log_iff_exp_le h0).2 hx'.1, by have := (Real.log_le_iff_le_exp h0).2 hx'.2; linarith⟩
            linarith
        _ ≤ _ := setLIntegral_le_lintegral _ _
    · rw [indicator_of_notMem hb, zero_mul]; exact bot_le
  have h2 := key.trans_lt hfin
  by_contra ht
  rw [not_lt, top_le_iff] at ht
  rw [ht, ENNReal.mul_top he0, ENNReal.mul_top hM] at h2
  exact lt_irrefl _ h2

/-- The length of a dilated lateral field. -/
theorem nu_dil {γ : ℝ} (hγ : Near γ) {a : ℝ} (ha : 0 < a) : ∀ᵐ Y ∂lat, ∀ B ⊆ ({0}ᶜ : Set ℝ), MeasurableSet B →
    nu γ (S03F1.comp hWin (S03A6B.dil a) Y) B = nu γ Y ((fun x => a * x) '' B) := by
  have hs := Real.sqrt_pos.2 ha
  have hdet : Real.sqrt a * (Real.sqrt a)⁻¹ - 0 * 0 = 1 := by rw [mul_inv_cancel₀ hs.ne']; ring
  have e1 : P88.mob (Real.sqrt a) 0 0 (Real.sqrt a)⁻¹ = S03A6B.dil a := by
    funext z
    have h1 : ((Real.sqrt a : ℝ) : ℂ) * (Real.sqrt a : ℝ) = a := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
    unfold P88.mob S03A6B.dil
    simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add, Complex.ofReal_inv, div_inv_eq_mul]
    rw [mul_right_comm, h1]
  have e2 : (fun x : ℝ => (Real.sqrt a * x + 0) / (0 * x + (Real.sqrt a)⁻¹)) = fun x => a * x := by
    funext x
    rw [add_zero, zero_mul, zero_add, div_inv_eq_mul, mul_right_comm, Real.mul_self_sqrt ha.le]
  have hP := lat_prob γ
  have hL := (S04C1.lat_class γ).2
  have hc := P87.U4_3_critical_covariance_of P149.local_chaos
  have hcf := S03A6B.conf_half ha
  have hin := S03F3.symm_half.1 a ha
  have hin' : lat.map (S03F1.comp hWin (S03A6B.dil a)) = lat := hin.2
  have hcm : Measurable (S03F1.comp hWin (S03A6B.dil a) : HField → HField) := S03F1.measurable_comp hcf
  have e3 : ∀ Y : HField, latField γ (S03F1.comp hWin (S03A6B.dil a) Y) = chg γ hWin (S03A6B.dil a) (latField γ Y) := fun Y =>
    S03A6B.lat_comp S03A6B.half_ne0' ha hcf Y
  have mchg : Measurable (chg γ hWin (S03A6B.dil a) : HField → HField) := measurable_chg γ hcf
  have hK : (lat.map (latField γ)).map (chg γ hWin (S03A6B.dil a)) = lat.map (latField γ) := by
    rw [AEMeasurable.map_map_of_aemeasurable mchg.aemeasurable (S04C1.aem_lat γ)]
    conv_rhs => rw [← hin']
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [hin']; exact S04C1.aem_lat γ) hcm.aemeasurable]
    exact Measure.map_congr (Eventually.of_forall fun Y => (e3 Y).symm)
  have h := P88.mob_packet (near_sub hγ) hc hP hdet (I := {0}ᶜ) isOpen_compl_singleton
    (fun x hx => ⟨hx, by simpa using hs.ne', by simpa using ⟨hs.ne', hx⟩⟩) hL (by rw [e1, hK]; exact hL)
  filter_upwards [ae_of_ae_map (S04C1.aem_lat γ) h] with Y hY B hB hBm
  have h2 := hY B hB hBm
  rw [e1, e2, ← e3] at h2
  exact h2

theorem band_all (x : ℝ) : ∫⁻ Y, nu 2 Y (bd ℝ x) ^ (1 / 2 : ℝ) ∂lat ≤ ∫⁻ Y, nu 2 Y (bd ℝ 0) ^ (1 / 2 : ℝ) ∂lat := by
  refine (S03A6B.inv_le (S03F3.symm_half.1 _ (Real.exp_pos (-x))) _).trans (lintegral_mono_ae ?_)
  filter_upwards [nu_dil near_two (Real.exp_pos (-x))] with Y hY
  rw [hY _ (P98.bd_ne x) (meas_bd x)]
  refine ENNReal.rpow_le_rpow (measure_mono ?_) (by norm_num)
  rintro _ ⟨t, ht, rfl⟩
  refine P98.dil_band ht ?_
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, zero_sub]

/-- **The moment of order 1/2 for the bead of weight 3**, `γ = 2`. -/
theorem size_half (s : Side) : ∫⁻ ω, size 2 (1 / 2) s ω ^ (1 / 2 : ℝ) ∂noise < ⊤ := by
  refine S04C1.band_moment (μ := lat) (ν := fun Y => (nu 2 Y).restrict s.ray) (ae_of_all _ fun Y => ?_) (fun x => ?_) (by norm_num) (by norm_num)
    (by norm_num) band_zero fun x => ?_
  · exact le_antisymm ((Measure.restrict_apply_le _ _).trans (lenM_zero _ _).le) bot_le
  · simp only [Measure.restrict_apply (meas_bd x)]
    exact (Measure.measurable_coe ((meas_bd x).inter (measurableSet_ray s))).comp_aemeasurable (aem_nu 2)
  · exact (lintegral_mono fun Y => ENNReal.rpow_le_rpow (Measure.restrict_apply_le _ _) (by norm_num)).trans (band_all x)

end CriticalFK.P280
