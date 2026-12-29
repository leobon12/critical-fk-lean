import CriticalFK.P123Low

/-!
# P123: uniform inverse moments of the lateral length, from Lemma 4.1
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P123

open CriticalFK.S04

theorem reg_zero (W : Window) : regular W (fun _ => (0 : ℝ)) = 0 := by
  refine S03S2.fext fun φ => ?_
  rw [S03S2.reg_apply (S03S2.loc_cont continuousOn_const)]
  simp

/-- The zero correction is controlled. -/
theorem controlled_zero {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Set ℂ) : ControlledCorrection P K fun _ _ => 0 := by
  have h : compactSup K (fun _ => 0) = 0 := by
    unfold compactSup
    refine le_antisymm (Real.sSup_nonpos ?_) (Real.sSup_nonneg ?_) <;>
      · rintro _ ⟨z, -, rfl⟩
        simp
  refine ⟨measurable_const, Eventually.of_forall fun _ => continuousOn_const, fun q _ => ?_⟩
  simp only [h, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, one_mul]
  exact ENNReal.one_lt_top

/-- **Inverse moments of the lateral length**, from the inverse moment clause of Lemma 4.1 without a
correction. -/
theorem lat_neg (h1 : CriticalFK.S04.L4_1_inverse) {q : ℝ} (hq : 0 < q) :
    ∃ γ₀ : ℝ, Subcritical γ₀ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
      ∫⁻ Y, latLen γ Y ^ (-q) ∂gaussField hWin latH ≤ C := by
  have hp : 0 < 4 * q := by positivity
  obtain ⟨Z, u, R, Y, D, E, hZ, hYm, hYl, hu, hs, hDm, hDf, hD, hEm, hEf, hE⟩ := coupling hp
  have hP := (S03S2.gff_iff_zb.1 hZ).1
  obtain ⟨γ₀, hγ₀, C, hC, hb⟩ := h1 PlaneField _ S11ZG.plane0 3 1 (5 / 2) (7 / 2) Z (fun _ _ => 0)
    ⟨one_pos, by norm_num, by norm_num, by norm_num⟩ hZ (fun K _ _ => controlled_zero _ K) (4 * q) hp
  refine ⟨γ₀, hγ₀, ENNReal.ofReal (Real.exp 4) ^ q *
    (∫⁻ h, D h ∂S11ZG.plane0 + (∫⁻ h, E h ∂S11ZG.plane0 + C)), ?_, fun γ hγ => ?_⟩
  · refine ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top).lt_top ?_
    exact ENNReal.add_lt_top.2 ⟨hDf.lt_top, ENNReal.add_lt_top.2 ⟨hEf.lt_top, hC⟩⟩
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := sub_mem' ⟨hγ₀.1.trans hγ.1, hγ.2⟩
  have hb' := hb γ ⟨hγ.1, hγ.2.le⟩
  simp only [reg_zero, add_zero, boundaryInitial, ite_eq_right hγ.2.ne] at hb'
  set N : PlaneField → ℝ≥0∞ := fun h => boundaryBelow γ I3 (S03F1.evenFld H3 (Z h)) J3 with hN
  have hbase : ∀ᵐ h ∂S11ZG.plane0, S04C1.Base γ (Y h) :=
    ae_of_ae_map hYm (by rw [hYl]; exact S04C1.base_ae hγ')
  have hpt : ∀ᵐ h ∂S11ZG.plane0, latLen γ (Y h) ^ (-q) ≤
      ENNReal.ofReal (Real.exp 4) ^ q * (D h + (E h + N h ^ (-(4 * q)))) := by
    filter_upwards [hs, hD, S03A9A.ae_edge hγ' hZ, hbase, ae_lt_top hDm hDf, ae_lt_top hEm hEf]
      with h a1 a2 a3 a4 a5 a6
    have hge := lat_ge hγ' hp (hu h) a1 a2 (hE h) a3 a4 a5.ne a6.ne
    have hc : ((3 : ℝ) : ℂ) ∈ Metric.closedBall ((3 : ℝ) : ℂ) (1 / 2) :=
      Metric.mem_closedBall_self (by norm_num)
    have d0 : 0 < D h := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le (a2 _ hc)
    have e0 : 0 < E h := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le (hE h 0 ⟨le_rfl, zero_le_two⟩)
    have h4 : ENNReal.ofReal (Real.exp 4) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    refine (low_pow hq (mul_ne_zero h4 (mul_ne_zero (ENNReal.rpow_pos d0 a5.ne).ne'
      (ENNReal.rpow_pos e0 a6.ne).ne')) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) a5.ne)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) a6.ne))) hge).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (mul_le_sq _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [← ENNReal.rpow_mul, show 2 / (4 * q) * q * 2 = 1 by field_simp; norm_num, ENNReal.rpow_one]
    · rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
      refine (mul_le_sq _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
      · have e : 1 / (4 * q) * q * (2 * 2) = 1 := by field_simp; norm_num
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, e, ENNReal.rpow_one]
      · rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 1; ring
  have hm : AEMeasurable (fun Y => latLen γ Y ^ (-q)) (S11ZG.plane0.map Y) := by
    rw [hYl]; exact (aem_latLen γ).pow_const _
  rw [← hYl, lintegral_map' hm hYm]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
    lintegral_add_left hDm, lintegral_add_left hEm]
  gcongr

end CriticalFK.P123
