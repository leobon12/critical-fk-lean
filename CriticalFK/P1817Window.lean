import CriticalFK.P1335Central

/-! P1817: the central window is symmetric up to a small probability. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1817
open I01

theorem ring_symm (k l : ℕ) : S03.ringKernel l k = S03.ringKernel k l := by
  unfold S03.ringKernel
  rw [add_comm l k, ← Nat.choose_symm_add]

def geo (P : ℝ) (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / P * Real.exp (-(1 / P)) ^ k)

theorem geo_sum {P : ℝ} (hP : 1 ≤ P) : ∑' k : ℕ, geo P k ≤ 2 := by
  have hP0 : 0 < P := by linarith
  set q := Real.exp (-(1 / P)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q * (1 + 1 / P) ≤ 1 := by
    have h1 := Real.add_one_le_exp (1 / P)
    calc q * (1 + 1 / P) ≤ q * Real.exp (1 / P) := by gcongr; linarith
      _ = 1 := by rw [hq, ← Real.exp_add]; simp
  have hq2 : q < 1 := by
    have : 0 < 1 / P := by positivity
    rw [hq]; exact (Real.exp_lt_exp.2 (show -(1 / P) < 0 by linarith)).trans_eq Real.exp_zero
  calc ∑' k : ℕ, geo P k = ENNReal.ofReal (∑' k : ℕ, 1 / P * q ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ((summable_geometric_of_lt_one hq0 hq2).mul_left _)).symm
    _ ≤ ENNReal.ofReal 2 := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq2, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        have h3 : 1 / P ≤ 1 := by rw [div_le_one hP0]; exact hP
        have h4 : 0 < 1 / P := by positivity
        nlinarith
    _ = 2 := by simp

theorem density_le {P : ℝ} (hP : 0 < P) {k l : ℕ} (h : l ≤ k) : ENNReal.ofReal (perimeterDensity P k) ≤ geo P l := by
  refine ENNReal.ofReal_le_ofReal ?_
  unfold perimeterDensity
  split_ifs with h0
  · rw [div_eq_mul_inv, mul_comm, one_div, ← Real.exp_nat_mul]
    gcongr
    have h1 : 0 ≤ P / k := by positivity
    have h2 : (l : ℝ) / P ≤ k / P := by gcongr
    have e : (l : ℝ) * -P⁻¹ = -(l / P) := by ring
    rw [e]; linarith
  · positivity

/-- A pair of perimeters in the window in one order only. -/
def Skew (k l : ℕ) : Prop := S03.centralWindow k l ∧ ¬ S03.centralWindow l k

theorem skew_le {k l : ℕ} (h : Skew k l) : l ≤ k := by
  by_contra hc
  push Not at hc
  refine h.2 ?_
  have h1 := h.1
  unfold S03.centralWindow at h1 ⊢
  rw [abs_sub_comm]
  exact h1.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hc.le) (by norm_num))

theorem skew_code {P : ℝ} (hP : 0 < P) : P659.codeIntensity P {c | Skew c.1.1 c.1.2} ≤ ∑' l : ℕ, geo P l * P660.far l := by
  unfold P659.codeIntensity
  rw [Measure.sum_apply _ .of_discrete, ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun l => ?_
  unfold P660.far
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  change (if 0 < k ∧ S03.centralWindow k l then ENNReal.ofReal (perimeterDensity P k * S03.ringKernel k l) •
      (S03.ringFillings k l).map (Sigma.mk (k, l)) else 0 : Measure P191.CutCode) _ ≤ _
  split_ifs with h1 h2 h2
  · rw [Measure.smul_apply, Measure.map_apply .of_discrete .of_discrete]
    have : (Sigma.mk (k, l) : _ → P191.CutCode) ⁻¹' {c | Skew c.1.1 c.1.2} = ∅ :=
      eq_empty_of_forall_notMem fun q hq => hq.2 h2
    rw [this]; simp
  · have := (P660.ring_law.2.2.2 k l).2.2
    have hm : Measurable (Sigma.mk (k, l) : _ → P191.CutCode) := .of_discrete
    have := (Measure.isProbabilityMeasure_map_iff (μ := S03.ringFillings k l) hm.aemeasurable).2 inferInstance
    rw [Measure.smul_apply, smul_eq_mul]
    refine (mul_le_mul_right prob_le_one _).trans ?_
    rw [mul_one, ENNReal.ofReal_mul (P659.density_nonneg P k), P660.rk, ring_symm k l]
    exact mul_le_mul_left (density_le hP (skew_le ⟨h1.2, h2⟩)) _
  · simp
  · simp

theorem far_sum : Tendsto (fun P : ℝ => ∑' l : ℕ, geo P l * P660.far l) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (P660.far_tendsto.eventually (ge_mem_nhds hε4))
  have h1 : Tendsto (fun P : ℝ => ENNReal.ofReal (2 * N / P)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 * (N : ℝ))
    simpa [div_eq_mul_inv] using ENNReal.tendsto_ofReal this
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  filter_upwards [h1.eventually (ge_mem_nhds hε2), eventually_ge_atTop 1] with P h2 hP
  have hP0 : 0 < P := by linarith
  have h3 : ∀ l : ℕ, geo P l * P660.far l ≤ (if l ∈ Finset.range N then ENNReal.ofReal (1 / P) * 2 else 0) + geo P l * (ε / 4) := by
    intro l
    by_cases hl : l < N
    · rw [ite_eq_left (Finset.mem_range.2 hl)]
      refine le_add_right (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (P660.far_le l))
      have : Real.exp (-(1 / P)) ^ l ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by have : 0 < 1 / P := by positivity
                                                                                                       linarith))
      calc 1 / P * Real.exp (-(1 / P)) ^ l ≤ 1 / P * 1 := by gcongr
        _ = _ := mul_one _
    · rw [ite_eq_right (fun h => hl (Finset.mem_range.1 h)), zero_add]
      exact mul_le_mul' le_rfl (hN l (not_lt.1 hl))
  refine (ENNReal.tsum_le_tsum h3).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_eq_sum (s := Finset.range N) fun k hk => ite_eq_right hk,
    Finset.sum_congr rfl fun k hk => ite_eq_left hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h4 : (N : ℝ≥0∞) * (ENNReal.ofReal (1 / P) * 2) = ENNReal.ofReal (2 * N / P) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; ring
  have h5 : (∑' l, geo P l) * (ε / 4) ≤ ε / 2 := by
    refine (mul_le_mul' (geo_sum hP) le_rfl).trans (le_of_eq ?_)
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  rw [h4]
  exact (add_le_add h2 h5).trans (ENNReal.add_halves ε).le

/-- **The window is symmetric for almost all maps.** -/
theorem skew_null : Tendsto (fun P : ℝ => pairLaw P {x | Skew (palmBlue x) (palmRed x)}) atTop (𝓝 0) := by
  obtain ⟨c, hc, hmass⟩ := P1311.mass_lower
  have hlim : Tendsto (fun P : ℝ => (ENNReal.ofReal c)⁻¹ * ∑' l : ℕ, geo P l * P660.far l) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul far_sum (.inr (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ => zero_le) ?_
  filter_upwards [hmass, eventually_gt_atTop 0] with P h1 hP
  have hae : ∀ᵐ x ∂pairLaw P, (P659.readCode x).1 = (palmBlue x, palmRed x) := by
    apply Measure.ae_smul_measure
    apply (ae_withDensity_iff (P659.palmWeight_measurable P)).mpr
    exact Eventually.of_forall fun x hx => P659.readCode_perimeters P660.ring_law hx
  calc pairLaw P {x | Skew (palmBlue x) (palmRed x)} ≤ pairLaw P (P659.readCode ⁻¹' {c | Skew c.1.1 c.1.2}) := by
        refine measure_mono_ae ?_
        filter_upwards [hae] with x hx h
        change Skew (P659.readCode x).1.1 (P659.readCode x).1.2
        rw [hx]; exact h
    _ = S48.mixedCode P {c | Skew c.1.1 c.1.2} := by
        rw [← Measure.map_apply P659.readCode_measurable .of_discrete, P659.pairLaw_readCode P660.ring_law]
    _ = (∫⁻ x, palmWeight P x ∂palmSource)⁻¹ * P659.codeIntensity P {c | Skew c.1.1 c.1.2} := by
        rw [P659.palmWeight_mass P660.ring_law]
        change ((P659.codeIntensity P univ)⁻¹ • P659.codeIntensity P) _ = _
        rw [Measure.smul_apply, smul_eq_mul]
    _ ≤ _ := mul_le_mul' (ENNReal.inv_le_inv.2 h1) (skew_code hP)

end CriticalFK.P1817
