import CriticalFK.P49Sobolev
import MoT.S15O3E
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P49
open ST2

/-- The round density integrates the polynomial-logarithmic envelope at both ends. -/
theorem round_envelope_integrable :
    Integrable (fun z : ℂ => ground z * (‖z‖ + ‖z‖⁻¹)) := by
  let B : Set ℂ := Metric.closedBall 0 1
  have hB : IsCompact B := isCompact_closedBall _ _
  have hm : Measurable (fun z : ℂ => ground z * (‖z‖ + ‖z‖⁻¹)) :=
    ground_continuous.measurable.mul (measurable_norm.add measurable_norm.inv)
  rw [← integrableOn_univ, ← Set.union_compl_self B, integrableOn_union]
  constructor
  · have hi := ((continuous_norm (E := ℂ)).locallyIntegrable.add
      MoT.SRO3.locInt_inv).integrableOn_isCompact hB
    apply (hi.const_mul 4).mono' hm.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ground_pos z).le (by positivity))]
    have hg : ground z ≤ 4 := by
      unfold ground
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg ‖z‖]
    exact mul_le_mul_of_nonneg_right hg (by positivity)
  · have hi : Integrable (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2)) :=
      integrable_rpow_neg_one_add_norm_sq (by norm_num)
    apply ((hi.const_mul 8).integrableOn).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hB.measurableSet.compl] with z hz
    have hr : 1 < ‖z‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
    have hd : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hs : ‖z‖ ≤ Real.sqrt (1 + ‖z‖ ^ 2) := by
      rw [Real.le_sqrt (norm_nonneg _) hd.le]
      linarith
    have hinv : ‖z‖⁻¹ ≤ ‖z‖ := by
      have h1 := inv_le_one_of_one_le₀ hr.le
      exact h1.trans hr.le
    have he : Real.sqrt (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ 2 =
        (1 + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 + ‖z‖ ^ 2) 2,
        ← Real.rpow_sub hd]
      congr 1
      norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ground_pos z).le (by positivity))]
    calc
      ground z * (‖z‖ + ‖z‖⁻¹) ≤
          ground z * (2 * Real.sqrt (1 + ‖z‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (ground_pos z).le
        linarith
      _ = 8 * (Real.sqrt (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ 2) := by
        unfold ground
        ring
      _ = _ := by rw [he]

/-- Every continuous path of cubic growth yields a round-square-integrable
radial function. The value assigned at the planar origin is irrelevant. -/
theorem goodPath_round_integrable {X : ℝ → ℝ} (h : MoT.S06O2.GoodPath X) :
    Integrable (fun z : ℂ => ground z * X (Real.log ‖z‖) ^ 2) := by
  obtain ⟨hX, C, hC, hb⟩ := h
  have hm : Measurable (fun z : ℂ => X (Real.log ‖z‖)) :=
    hX.measurable.comp (Real.measurable_log.comp measurable_norm)
  apply (round_envelope_integrable.const_mul ((C * 216) ^ 2)).mono'
    (ground_continuous.measurable.mul (hm.pow_const 2)).aestronglyMeasurable
  have h0 : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with z hz
  have hr := norm_pos_iff.mpr hz
  set x := Real.log ‖z‖
  have h1 : (1 + |x|) ^ 3 ≤ 216 * Real.exp (|x| / 2) := by
    have h2 := MoT.SRO3.cube_le_exp (x := |x| / 2) (by positivity)
    have h3 : (1 + |x|) ^ 3 ≤ (2 * (1 + |x| / 2)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    rw [mul_pow] at h3
    linarith
  have h2 : |X x| ≤ C * 216 * Real.exp (|x| / 2) :=
    (hb x).trans (by rw [mul_assoc]; gcongr)
  have h3 : Real.exp (|x| / 2) ^ 2 = Real.exp |x| := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hs : X x ^ 2 ≤ (C * 216) ^ 2 * (‖z‖ + ‖z‖⁻¹) := by
    calc
      _ = |X x| ^ 2 := (sq_abs _).symm
      _ ≤ (C * 216 * Real.exp (|x| / 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = (C * 216) ^ 2 * Real.exp |x| := by rw [mul_pow, h3]
      _ ≤ _ := by gcongr; exact MoT.SRO3.exp_abs_log_le hr
  change ‖ground z * X (Real.log ‖z‖) ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ground_pos z).le (sq_nonneg _))]
  have ht := mul_le_mul_of_nonneg_left hs (ground_pos z).le
  simpa only [mul_left_comm, mul_assoc, x] using ht

/-- Square-integrable round scalar functions define continuous linear forms. -/
theorem round_regular_exists_bound (r : ℂ → ℝ) (hr : Measurable r)
    (hi : Integrable (fun z => ground z * r z ^ 2))
    (hloc : LocallyIntegrableOn r (points (⊤ : Window))) :
    ∃ H : HMinusOne, scalarPlane H = regular ⊤ r ∧
      ‖H‖ ^ 2 ≤ ∫ z, ground z * r z ^ 2 := by
  let F : ℂ → EuclideanSpace ℝ (Fin 3) := fun z =>
    WithLp.toLp 2 ![Real.sqrt (ground z) * r z, 0, 0]
  have hm : Measurable F := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact ground_continuous.measurable.sqrt.mul hr
    · exact measurable_const
    · exact measurable_const
  have hsq (z : ℂ) : ‖F z‖ ^ 2 = ground z * r z ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, zero_pow (by decide : 2 ≠ 0), add_zero, mul_pow,
      Real.sq_sqrt (ground_pos z).le]
  have hmem : MemLp F 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    simpa only [hsq] using hi
  let H : HMinusOne := (innerSL ℝ (hmem.toLp F)).comp hOneSubmodule.subtypeL
  have hH (φ : PlaneTest) : H (hOneTest φ) = ∫ z, ground z * r z * φ z := by
    change inner ℝ (hmem.toLp F) (jetLp φ) = _
    rw [L2.inner_def, jetLp, dite_eq_left (roundJet_memLp φ)]
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp, (roundJet_memLp φ).coeFn_toLp] with z h1 h2
    rw [h1, h2]
    change (∑ i : Fin 3, inner ℝ (F z i) (roundJet φ z i)) = _
    simp only [F, roundJet, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, RCLike.inner_apply, zero_mul, add_zero]
    have hs := Real.sq_sqrt (ground_pos z).le
    simp only [conj_trivial]
    linear_combination r z * φ z * hs
  refine ⟨H, ?_, ?_⟩
  · ext φ
    rw [scalarPlane_spec H φ, hH, Lib.N25_2.regular_apply hloc]
    apply integral_congr_ae
    filter_upwards [] with z
    rw [dividedTest_apply]
    field_simp [ne_of_gt (ground_pos z)]
  · have hb : ‖H‖ ≤ ‖hmem.toLp F‖ := by
      apply H.opNorm_le_bound (norm_nonneg _)
      intro v
      change ‖inner ℝ (hmem.toLp F) (v : JetSpace)‖ ≤ ‖hmem.toLp F‖ * ‖v‖
      exact norm_inner_le_norm (𝕜 := ℝ) (hmem.toLp F) (v : JetSpace)
    have he : ‖hmem.toLp F‖ ^ 2 = ∫ z, ground z * r z ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hmem.coeFn_toLp] with z hz
      rw [hz, real_inner_self_eq_norm_sq, hsq]
    rw [← he]
    exact pow_le_pow_left₀ (norm_nonneg H) hb 2

theorem round_regular_exists (r : ℂ → ℝ) (hr : Measurable r)
    (hi : Integrable (fun z => ground z * r z ^ 2))
    (hloc : LocallyIntegrableOn r (points (⊤ : Window))) :
    ∃ H : HMinusOne, scalarPlane H = regular ⊤ r := by
  obtain ⟨H, he, _⟩ := round_regular_exists_bound r hr hi hloc
  exact ⟨H, he⟩

theorem norm_regular_scalar_le (r : ℂ → ℝ) (hr : Measurable r)
    (hi : Integrable (fun z => ground z * r z ^ 2))
    (hloc : LocallyIntegrableOn r (points (⊤ : Window)))
    {H : HMinusOne} (he : scalarPlane H = regular ⊤ r) :
    ‖H‖ ^ 2 ≤ ∫ z, ground z * r z ^ 2 := by
  obtain ⟨K, hK, hb⟩ := round_regular_exists_bound r hr hi hloc
  have hHK := scalarPlane_injective (he.trans hK.symm)
  simpa only [hHK] using hb

end CriticalFK.P49
