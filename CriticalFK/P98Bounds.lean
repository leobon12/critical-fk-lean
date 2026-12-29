import CriticalFK.P98Weights
import CriticalFK.P98Tail
import CriticalFK.P98FreeArea
import CriticalFK.P98FreeEdge

/-! P98: uniform moments and tails of the area and the length of the disk below the critical value. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98
open CriticalFK.S04 (drift stripNoiseLaw StripNoise StripField stripShape)
open MoT.S04C1 (wt bd)

theorem drift_range {γ₀ γ : ℝ} (h0 : 0 < γ₀) (hγ : γ ∈ Ioo γ₀ 2) : drift γ ∈ Icc 0 (2 / γ₀) := by
  have hp : 0 < γ := h0.trans hγ.1
  refine ⟨(P90.drift_pos ⟨hp, hγ.2⟩).le, ?_⟩
  have h1 : 2 / γ ≤ 2 / γ₀ := div_le_div_of_nonneg_left two_pos.le h0 hγ.1.le
  have h2 : drift γ = 2 / γ + γ / 2 - γ := rfl
  linarith

/-- Dividing out the probability of tame paths. -/
theorem div_tame {M : ℕ} (hM : S03F3.radLaw 2 (tame M) ≠ 0) {a b : ℝ≥0∞} (h : S03F3.radLaw 2 (tame M) * a ≤ b) :
    a ≤ (S03F3.radLaw 2 (tame M))⁻¹ * b := by
  have hp := (S03F3.radLaw_spec (v := 2) zero_le_two).1
  rw [← ENNReal.mul_le_iff_le_inv hM (measure_ne_top _ _)]
  exact h

theorem latA_bands (hW : S04.U4_2_whitney) : ∃ q γ₀ : ℝ, 0 < q ∧ q ≤ 1 ∧ S04.Subcritical γ₀ ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2, ∀ x, ∫⁻ Y, latA γ Y (bd ℂ x) ^ q ∂latLaw ≤ C) ∧
    ∀ η : ℝ≥0∞, 0 < η → ∃ θ : ℝ, 0 < θ ∧ ∀ γ ∈ Ioo γ₀ 2, ∀ x, ∫⁻ Y, latA γ Y (bd ℂ x ∩ flat θ) ^ q ∂latLaw ≤ η := by
  obtain ⟨q, γ₀, hq, hq1, hγ₀, ⟨C, hC, h1⟩, h2⟩ := free_area hW
  obtain ⟨M, hM⟩ := exists_tame
  have hmem : ∀ γ ∈ Ioo γ₀ 2, γ ∈ Ioo (0 : ℝ) 2 := fun γ h => ⟨(sub_mem hγ₀).1.trans h.1, h.2⟩
  set E := ENNReal.ofReal (Real.exp (16 + 2 * M)) ^ q with hE
  have hEt : E < ⊤ := ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top
  have hE0 : E ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)) ENNReal.ofReal_ne_top).ne'
  have hMi : (S03F3.radLaw 2 (tame M))⁻¹ < ⊤ := ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hM)
  have key : ∀ γ ∈ Ioo γ₀ 2, ∀ θ x, ∫⁻ Y, latA γ Y (bd ℂ x ∩ flat θ) ^ q ∂latLaw ≤
      (S03F3.radLaw 2 (tame M))⁻¹ * (E * ∫⁻ h, S01.normalizedChaos γ h (bd ℂ (-4) ∩ flat θ) ^ q ∂freeLaw) :=
    fun γ hγ θ x => div_tame hM (lat_area_free (hmem γ hγ) hq M x θ)
  refine ⟨q, γ₀, hq, hq1, hγ₀, ⟨(S03F3.radLaw 2 (tame M))⁻¹ * (E * C), ENNReal.mul_lt_top hMi (ENNReal.mul_lt_top hEt hC),
    fun γ hγ x => ?_⟩, fun η hη => ?_⟩
  · have h3 := key γ hγ 1 x
    rw [flat_one, inter_univ, inter_univ] at h3
    have h4 := h1 γ hγ 1
    rw [flat_one, inter_univ] at h4
    exact h3.trans (by gcongr)
  · let c := (S03F3.radLaw 2 (tame M))⁻¹ * E
    have hct : c ≠ ⊤ := (ENNReal.mul_lt_top hMi hEt).ne
    obtain ⟨θ, hθ, h3⟩ := h2 (η / c) (ENNReal.div_pos hη.ne' hct)
    refine ⟨θ, hθ, fun γ hγ x => (key γ hγ θ x).trans ?_⟩
    rw [← mul_assoc]
    exact (mul_le_mul_right (h3 γ hγ) c).trans ENNReal.mul_div_le

theorem latB_bands (hC : S04.U4_2_local_chaos) : ∃ q γ₀ : ℝ, 0 < q ∧ q ≤ 1 ∧ γ₀ ∈ Ico (0 : ℝ) 2 ∧
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2, ∀ x, ∫⁻ Y, latB γ Y (bd ℝ x) ^ q ∂latLaw ≤ C := by
  obtain ⟨q, γ₀, hq, hq1, hγ₀, C, hCt, h1⟩ := free_edge hC
  obtain ⟨M, hM⟩ := exists_tame
  have hEt : ENNReal.ofReal (Real.exp (16 + 2 * M)) ^ q < ⊤ := ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top
  have hMi : (S03F3.radLaw 2 (tame M))⁻¹ < ⊤ := ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hM)
  refine ⟨q, γ₀, hq, hq1, hγ₀, _, ENNReal.mul_lt_top hMi (ENNReal.mul_lt_top hEt hCt), fun γ hγ x => ?_⟩
  exact (div_tame hM (lat_edge_free ⟨hγ₀.1.trans_lt hγ.1, hγ.2⟩ hq M x)).trans (by gcongr; exact h1 γ hγ)

theorem measurable_latA (γ : ℝ) {A : Set ℂ} (hA : MeasurableSet A) : Measurable fun Y => latA γ Y A := measurable_lat_area γ hA

theorem measurable_latB (γ : ℝ) {A : Set ℝ} (hA : MeasurableSet A) : Measurable fun Y => latB γ Y A := measurable_lat_edge γ hA

/-- Moments of the area below the critical value: total, far away, and near the boundary lines. -/
theorem area_moments (hW : S04.U4_2_whitney) : ∃ q γ₀ : ℝ, 0 < q ∧ q ≤ 1 ∧ S04.Subcritical γ₀ ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2, ∫⁻ ω, S04.stripArea γ (stripShape γ ω) univ ^ q ∂stripNoiseLaw ≤ C) ∧
    (∀ η : ℝ≥0∞, 0 < η → ∃ K : ℕ, ∀ γ ∈ Ioo γ₀ 2,
      ∫⁻ ω, S04.stripArea γ (stripShape γ ω) (Complex.exp ⁻¹' far ℂ K) ^ q ∂stripNoiseLaw ≤ η) ∧
    ∀ η : ℝ≥0∞, 0 < η → ∃ θ : ℝ, 0 < θ ∧ ∀ γ ∈ Ioo γ₀ 2,
      ∫⁻ ω, S04.stripArea γ (stripShape γ ω) (Complex.exp ⁻¹' flat θ) ^ q ∂stripNoiseLaw ≤ η := by
  obtain ⟨q, γ₀, hq, hq1, hγ₀, ⟨C, hC, h1⟩, h2⟩ := latA_bands hW
  have h0 := (sub_mem hγ₀).1
  have hmem : ∀ γ ∈ Ioo γ₀ 2, γ ∈ Ioo (0 : ℝ) 2 := fun γ h => ⟨h0.trans h.1, h.2⟩
  obtain ⟨g, hg, hT⟩ := band_tail hq hq1 h0 (2 / γ₀)
  have key : ∀ γ ∈ Ioo γ₀ 2, ∀ (K : ℕ) (A : Set ℂ), MeasurableSet A → (∀ n < K, ∀ e, bd ℂ (S04C1.unitBand e n) ∩ A = ∅) →
      ∫⁻ ω, S04.stripArea γ (stripShape γ ω) (Complex.exp ⁻¹' A) ^ q ∂stripNoiseLaw ≤ 2 * C * ∑' n, g (n + K) := fun γ hγ K A hA hK => by
    refine le_trans (le_of_eq (lintegral_congr_ae ((area_wt (hmem γ hγ)).mono fun ω hω => ?_)))
      (hT ℂ HField latLaw (latA γ) C (ae_of_all _ (latA_zero γ)) (fun x => (measurable_latA γ (meas_bd ℂ x)).aemeasurable)
        (h1 γ hγ) (drift γ) (drift_range h0 hγ) γ hγ.1.le K A hK)
    show _ ^ q = _ ^ q
    rw [hω A hA]
  refine ⟨q, γ₀, hq, hq1, hγ₀, ⟨2 * C * ∑' n, g (n + 0), ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hC)
    (lt_top_iff_ne_top.2 hg), fun γ hγ => key γ hγ 0 univ MeasurableSet.univ (fun n hn => absurd hn (Nat.not_lt_zero n))⟩,
    fun η hη => ?_, fun η hη => ?_⟩
  · obtain ⟨K, hK⟩ := tail_small hg hC hη
    exact ⟨K, fun γ hγ => (key γ hγ K _ (measurableSet_far ℂ K) (bands_far K)).trans hK⟩
  · have hS : (∑' n, g n) < ⊤ := lt_top_iff_ne_top.2 hg
    have hct : 2 * ((∑' n, g n) + 1) ≠ ⊤ := (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨hS, ENNReal.one_lt_top⟩)).ne
    obtain ⟨θ, hθ, h3⟩ := h2 (η / (2 * ((∑' n, g n) + 1))) (ENNReal.div_pos hη.ne' hct)
    refine ⟨θ, hθ, fun γ hγ => ?_⟩
    have hF := measurableSet_flat θ
    have h4 := hT ℂ HField latLaw (fun Y => (latA γ Y).restrict (flat θ)) (η / (2 * ((∑' n, g n) + 1)))
      (ae_of_all _ fun Y => le_antisymm ((Measure.restrict_apply_le _ _).trans (latA_zero γ Y).le) bot_le)
      (fun x => by
        simp only [Measure.restrict_apply (meas_bd ℂ x)]
        exact (measurable_latA γ ((meas_bd ℂ x).inter hF)).aemeasurable)
      (fun x => by
        simp only [Measure.restrict_apply (meas_bd ℂ x)]
        exact h3 γ hγ x) (drift γ) (drift_range h0 hγ) γ hγ.1.le 0 univ (fun n hn => absurd hn (Nat.not_lt_zero n))
    refine le_trans (le_of_eq (lintegral_congr_ae ((area_wt (hmem γ hγ)).mono fun ω hω => ?_))) (h4.trans ?_)
    · show _ ^ q = _ ^ q
      rw [hω _ hF, Measure.restrict_univ]
    · calc _ ≤ 2 * (η / (2 * ((∑' n, g n) + 1))) * ((∑' n, g n) + 1) := by gcongr; exact le_self_add
        _ = (2 * ((∑' n, g n) + 1)) * (η / (2 * ((∑' n, g n) + 1))) := by ring
        _ ≤ η := ENNReal.mul_div_le

/-- Moments of the length below the critical value: total, and near the origin or infinity. -/
theorem len_moments (hC : S04.U4_2_local_chaos) : ∃ q γ₀ : ℝ, 0 < q ∧ q ≤ 1 ∧ γ₀ ∈ Ico (0 : ℝ) 2 ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2, ∫⁻ ω, lenB γ ω univ ^ q ∂stripNoiseLaw ≤ C) ∧
    ∀ η : ℝ≥0∞, 0 < η → ∃ K : ℕ, ∀ γ ∈ Ioo γ₀ 2, ∫⁻ ω, lenB γ ω (far ℝ K) ^ q ∂stripNoiseLaw ≤ η := by
  obtain ⟨q, γ₁, hq, hq1, hγ₁, C, hC, h1'⟩ := latB_bands hC
  let γ₀ : ℝ := max γ₁ 1
  have h0 : 0 < γ₀ := lt_max_of_lt_right one_pos
  have h1 : ∀ γ ∈ Ioo γ₀ 2, ∀ x, ∫⁻ Y, latB γ Y (bd ℝ x) ^ q ∂latLaw ≤ C := fun γ hγ => h1' γ ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩
  have hmem : ∀ γ ∈ Ioo γ₀ 2, γ ∈ Ioo (0 : ℝ) 2 := fun γ h => ⟨h0.trans h.1, h.2⟩
  obtain ⟨g, hg, hT⟩ := band_tail hq hq1 (half_pos h0) (2 / γ₀)
  have key : ∀ γ ∈ Ioo γ₀ 2, ∀ (K : ℕ) (A : Set ℝ), MeasurableSet A → (∀ n < K, ∀ e, bd ℝ (S04C1.unitBand e n) ∩ A = ∅) →
      ∫⁻ ω, lenB γ ω A ^ q ∂stripNoiseLaw ≤ 2 * C * ∑' n, g (n + K) := fun γ hγ K A hA hK => by
    refine le_trans (le_of_eq (lintegral_congr_ae ((len_wt (hmem γ hγ)).mono fun ω hω => ?_)))
      (hT ℝ HField latLaw (latB γ) C (ae_of_all _ (latB_zero γ)) (fun x => (measurable_latB γ (meas_bd ℝ x)).aemeasurable)
        (h1 γ hγ) (drift γ) (drift_range h0 hγ) (γ / 2) (by linarith [hγ.1]) K A hK)
    show _ ^ q = _ ^ q
    rw [hω A hA]
  refine ⟨q, γ₀, hq, hq1, ⟨h0.le, max_lt hγ₁.2 one_lt_two⟩, ⟨2 * C * ∑' n, g (n + 0), ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hC)
    (lt_top_iff_ne_top.2 hg), fun γ hγ => key γ hγ 0 univ MeasurableSet.univ (fun n hn => absurd hn (Nat.not_lt_zero n))⟩,
    fun η hη => ?_⟩
  obtain ⟨K, hK⟩ := tail_small hg hC hη
  exact ⟨K, fun γ hγ => (key γ hγ K _ (measurableSet_far ℝ K) (bands_far K)).trans hK⟩

end CriticalFK.P98
