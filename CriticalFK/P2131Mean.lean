import CriticalFK.P2131Tail

/-! P2131: `P2131.code_mean` for the samples of random size and of exact size (`free_tail`, `unit_tail`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2131
open S03 S48 I01 P1836

/-- The weight of a sample. -/
def longOf (P M : ℝ) (x : PalmSample) : ℝ≥0∞ := longInv P M (palmBlue x, palmRed x)

theorem code_pair (P : ℝ) : ∀ᵐ x ∂pairLaw P, (P659.readCode x).1 = (palmBlue x, palmRed x) := by
  filter_upwards [P505.pairLaw_cut P505.ring_law P] with x ⟨pair, h⟩
  exact (P1161.cut_code h).2.2

/-- **Random size.** -/
theorem free_tail : ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ M : ℝ, 1 ≤ M → ∫⁻ x, longOf P M x ∂pairLaw P ≤ ENNReal.ofReal (C / M) := by
  obtain ⟨C, hC, h⟩ := code_mean
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with P h M hM
  have h1 := h M hM 1 univ fun p _ => by have := P660.ring_prob p.1 p.2; exact prob_le_one
  rw [mul_one] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [← P659.pairLaw_readCode P660.ring_law, lintegral_map .of_discrete P659.readCode_measurable]
  refine lintegral_congr_ae ?_
  filter_upwards [code_pair P] with x hx
  rw [indicator_univ, hx]; rfl

/-- **Exact size.** -/
theorem unit_tail : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ M : ℝ, 1 ≤ M → ∫⁻ x, longOf (unitScale n) M x ∂exactPalmLaw n (unitScale n) ≤ ENNReal.ofReal (C / M) := by
  obtain ⟨C, hC, h⟩ := code_mean
  obtain ⟨K, hK, hv⟩ := P1906.volume_bound
  obtain ⟨A, hA, hsize⟩ := P1161.size_probability
  have e1 : 0 < Real.exp (1 / 2) := Real.exp_pos _
  refine ⟨A.toReal * (C * (K * Real.exp (1 / 2))) + 1, by positivity, ?_⟩
  have hB : Tendsto (fun n : ℕ => B (n + 1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hsize, P1835.unit_atTop.eventually h, (tendsto_add_atTop_nat 1).eventually hv, hB.eventually_ge_atTop 2] with n h1 h2 h3 h4 M hM
  have hP := unitScale_pos n
  have hPB : unitScale n = B (n + 1) := max_eq_right h4
  have hM0 : 0 < M := by linarith
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hprob : IsProbabilityMeasure (pairLaw (unitScale n)) := P659.pairLaw_probability P660.ring_law hP
  change 1 ≤ A * ((n + 1 : ℕ) : ℝ≥0∞) * pairLaw (unitScale n) (P594.sizeSet n) at h1
  have h0 : pairLaw (unitScale n) (P594.sizeSet n) ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact absurd h1 (by simp)
  have ht := measure_ne_top (pairLaw (unitScale n)) (P594.sizeSet n)
  have hi : (pairLaw (unitScale n) (P594.sizeSet n))⁻¹ ≤ A * ((n + 1 : ℕ) : ℝ≥0∞) := by
    rw [← one_div]; exact ENNReal.div_le_of_le_mul h1
  set D : Set P191.CutCode := {c | c.2.2 ∈ volumeConstraint (n + 1) c.1.1 c.1.2} with hDd
  have hs : ∫⁻ x in P594.sizeSet n, longOf (unitScale n) M x ∂pairLaw (unitScale n) ≤ ENNReal.ofReal (C / M) * ENNReal.ofReal (K * Real.exp (1 / 2) / (n + 1 : ℕ)) := by
    refine le_trans ?_ (h2 M hM _ D fun p hp => ?_)
    · rw [← P659.pairLaw_readCode P660.ring_law, lintegral_map .of_discrete P659.readCode_measurable, ← lintegral_indicator (P594.measurableSet_size n)]
      refine lintegral_mono_ae ?_
      filter_upwards [code_pair (unitScale n), P1161.code_volume (unitScale n)] with x a1 a2
      by_cases hx : x ∈ P594.sizeSet n
      · have hx' : x.1 = n := hx
        rw [hx'] at a2
        rw [indicator_of_mem hx, indicator_of_mem (show P659.readCode x ∈ D from a2), a1]; rfl
      · rw [indicator_of_notMem hx]; exact zero_le
    · refine P1906.fill_mass (n + 1) p.1 p.2 fun j => ?_
      have hk0 : (0 : ℝ) < p.1 := hP.trans_le hp
      rw [le_div_iff₀ hn0, mul_comm]
      refine (h3 p.1 (by exact_mod_cast hk0) j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le)
      have : B (n + 1) / p.1 ≤ 1 := by rw [div_le_one hk0, ← hPB]; exact hp
      linarith
  rw [P594.exact_eq h0 ht, lintegral_smul_measure, smul_eq_mul]
  refine (mul_le_mul' hi hs).trans ?_
  have eA : A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hA).symm
  conv_lhs => rw [eA, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : A.toReal * ((n + 1 : ℕ) : ℝ) * (C / M * (K * Real.exp (1 / 2) / ((n + 1 : ℕ) : ℝ))) = A.toReal * (C * (K * Real.exp (1 / 2))) / M := by field_simp
  rw [e2]
  exact div_le_div_of_nonneg_right (by linarith) hM0.le

end CriticalFK.P2131
