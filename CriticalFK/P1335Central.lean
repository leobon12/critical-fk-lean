import CriticalFK.P1335Kernel
import CriticalFK.P1335Facts
import CriticalFK.P1311Mass
import CriticalFK.P659Law

/-! P1335: the discrepancy of the marked loop has no atom in the limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01

/-- The mixing density has bounded total mass. -/
theorem density_sum {P : ℝ} (hP : 1 ≤ P) : ∑' k : ℕ, ENNReal.ofReal (perimeterDensity P k) ≤ 2 := by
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
  have h1 : ∀ k : ℕ, perimeterDensity P k ≤ 1 / P * q ^ k := by
    intro k
    unfold perimeterDensity
    split_ifs with h
    · rw [div_eq_mul_inv, mul_comm, one_div]
      gcongr
      rw [hq, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ P / k := by positivity
      have e : (k:ℝ) * -(1 / P) = -(k / P) := by ring
      rw [e]; linarith
    · positivity
  calc ∑' k : ℕ, ENNReal.ofReal (perimeterDensity P k) ≤ ∑' k : ℕ, ENNReal.ofReal (1 / P * q ^ k) := ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (h1 k)
    _ = ENNReal.ofReal (∑' k : ℕ, 1 / P * q ^ k) := (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ((summable_geometric_of_lt_one hq0 hq2).mul_left _)).symm
    _ ≤ ENNReal.ofReal 2 := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq2, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        have h3 : 1 / P ≤ 1 := by rw [div_le_one hP0]; exact hP
        have h4 : 0 < 1 / P := by positivity
        nlinarith
    _ = 2 := by simp

/-- The sum over the length of the ring, on one level of the discrepancy. -/
theorem level_sum {P : ℝ} (hP : 1 ≤ P) {N : ℕ} (hN : 0 < N) :
    ∑' k : ℕ, ENNReal.ofReal (perimeterDensity P k * (1 / Real.sqrt k)) ≤ ENNReal.ofReal (N / P) + ENNReal.ofReal (1 / Real.sqrt N) * 2 := by
  have hP0 : 0 < P := by linarith
  have h0 : ∀ k, 0 ≤ perimeterDensity P k := P659.density_nonneg P
  have h1 : ∀ k : ℕ, ENNReal.ofReal (perimeterDensity P k * (1 / Real.sqrt k)) ≤
      (if k ∈ Finset.range N then ENNReal.ofReal (1 / P) else 0) + ENNReal.ofReal (1 / Real.sqrt N) * ENNReal.ofReal (perimeterDensity P k) := by
    intro k
    by_cases hk : k < N
    · rw [ite_eq_left (Finset.mem_range.2 hk)]
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      unfold perimeterDensity
      split_ifs with h
      · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast h.2
        have h2 : 1 / Real.sqrt k ≤ 1 := by
          rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 hk1
        have h3 : Real.exp (-((k:ℝ) / P) - P / k) ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 ≤ (k:ℝ) / P := by positivity
                                                                                   have : 0 ≤ P / (k:ℝ) := by positivity
                                                                                   linarith)
        calc Real.exp (-((k:ℝ) / P) - P / k) / P * (1 / Real.sqrt k) ≤ 1 / P * 1 := by gcongr
          _ = _ := mul_one _
      · rw [zero_mul]; positivity
    · rw [ite_eq_right (fun h => hk (Finset.mem_range.1 h)), zero_add, ← ENNReal.ofReal_mul (by positivity), mul_comm]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (h0 k))
      push Not at hk
      have : (0:ℝ) < N := by exact_mod_cast hN
      gcongr
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_eq_sum (s := Finset.range N) fun k hk => ite_eq_right hk]
  gcongr
  · rw [Finset.sum_congr rfl fun k hk => ite_eq_left hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
  · exact density_sum hP

theorem code_level (P : ℝ) (κ : ℤ) : P659.codeIntensity P {c | (c.1.1 : ℤ) - c.1.2 = κ} ≤ ∑' k : ℕ, ENNReal.ofReal (perimeterDensity P k * (1 / Real.sqrt k)) := by
  unfold P659.codeIntensity
  rw [Measure.sum_apply _ .of_discrete, ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun k => ?_
  have h1 : ∀ l : ℕ, ((if 0 < k ∧ S03.centralWindow k l then ENNReal.ofReal (perimeterDensity P k * S03.ringKernel k l) •
      (S03.ringFillings k l).map (Sigma.mk (k, l)) else 0 : Measure P191.CutCode)) {c | (c.1.1 : ℤ) - c.1.2 = κ} ≤
      if l = ((k:ℤ) - κ).toNat then ENNReal.ofReal (perimeterDensity P k * (1 / Real.sqrt k)) else 0 := by
    intro l
    split_ifs with h2 h3 h3
    · have := (P660.ring_law.2.2.2 k l).2.2
      have hm : Measurable (Sigma.mk (k, l) : _ → P191.CutCode) := .of_discrete
      have := (Measure.isProbabilityMeasure_map_iff (μ := S03.ringFillings k l) hm.aemeasurable).2 inferInstance
      rw [Measure.smul_apply, smul_eq_mul]
      refine (mul_le_mul_right prob_le_one _).trans ?_
      rw [mul_one]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((kernel_le k l).trans ?_) (P659.density_nonneg P k))
      have hk : (0:ℝ) < k := by exact_mod_cast h2.1
      gcongr
      have : (0:ℝ) ≤ l := Nat.cast_nonneg _
      linarith
    · rw [Measure.smul_apply, Measure.map_apply .of_discrete .of_discrete]
      have : (Sigma.mk (k, l) : _ → P191.CutCode) ⁻¹' {c | (c.1.1 : ℤ) - c.1.2 = κ} = ∅ := by
        refine eq_empty_of_forall_notMem fun q hq => h3 ?_
        change (k:ℤ) - l = κ at hq
        omega
      rw [this]; simp
    · simp
    · simp
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [tsum_ite_eq]

theorem Central_of : CentralFact := by
  intro κ
  obtain ⟨c, hc, hmass⟩ := P1311.mass_lower
  have hB : ∀ P : ℝ, pairLaw P {x | (palmBlue x : ℤ) - palmRed x = κ} ≤ (∫⁻ x, palmWeight P x ∂palmSource)⁻¹ * P659.codeIntensity P {c | (c.1.1 : ℤ) - c.1.2 = κ} := by
    intro P
    have hae : ∀ᵐ x ∂pairLaw P, (P659.readCode x).1 = (palmBlue x, palmRed x) := by
      apply Measure.ae_smul_measure
      apply (ae_withDensity_iff (P659.palmWeight_measurable P)).mpr
      exact Eventually.of_forall fun x hx => P659.readCode_perimeters P660.ring_law hx
    calc pairLaw P {x | (palmBlue x : ℤ) - palmRed x = κ} ≤ pairLaw P (P659.readCode ⁻¹' {c | (c.1.1 : ℤ) - c.1.2 = κ}) := by
          refine measure_mono_ae ?_
          filter_upwards [hae] with x hx h
          change ((P659.readCode x).1.1 : ℤ) - (P659.readCode x).1.2 = κ
          rw [hx]; exact h
      _ = S48.mixedCode P {c | (c.1.1 : ℤ) - c.1.2 = κ} := by
          rw [← Measure.map_apply P659.readCode_measurable .of_discrete, P659.pairLaw_readCode P660.ring_law]
      _ = _ := by
          rw [P659.palmWeight_mass P660.ring_law]
          change ((P659.codeIntensity P univ)⁻¹ • P659.codeIntensity P) _ = _
          rw [Measure.smul_apply, smul_eq_mul]
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hlim : Tendsto (fun N : ℕ => (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal (1 / Real.sqrt N) + ENNReal.ofReal (1 / Real.sqrt N) * 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ENNReal.ofReal (1 / Real.sqrt N)) atTop (𝓝 0) := by
      have := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      simpa [one_div, Function.comp_def] using ENNReal.tendsto_ofReal this
    have hc' : (ENNReal.ofReal c)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne'
    have h2 := ENNReal.Tendsto.const_mul (h1.add (ENNReal.Tendsto.mul_const (b := 2) h1 (.inr (by simp)))) (.inr hc')
    simpa using h2
  obtain ⟨N, h1, h2⟩ := ((hlim.eventually_le_const hε).and (eventually_gt_atTop 0)).exists
  have hN : (0:ℝ) < N := by exact_mod_cast h2
  filter_upwards [hmass, eventually_ge_atTop 1, eventually_ge_atTop ((N:ℝ) * Real.sqrt N)] with P p1 p2 p3
  refine (hB P).trans (le_trans ?_ h1)
  gcongr
  refine (code_level P κ).trans ((level_sum p2 h2).trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl))
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  rw [div_le_div_iff₀ (by linarith) hs]; linarith

end CriticalFK.P1335
