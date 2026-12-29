import CriticalFK.P41Law
import CriticalFK.P41KernelBounds

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P41
open S31 MoT.S04L1

lemma weight_pos {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) : 0 < weight δ R :=
  lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hR) (Real.exp_pos _))
    (weight_lower hδ hR.le)

lemma qKer_mass (δ : ℝ) {t : ℝ≥0} (ht : 0 < t) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (qKer 1 δ t R y) = 1 := by
  haveI : ∀ y, IsProbabilityMeasure (condPosFrom 1 δ y) := isProbabilityMeasure' 1 δ
  have h := isQMarkov_condPosFrom (by norm_num : (0 : ℝ) < 1) δ R hR.le t ht
    (fun _ => 1) measurable_const
  simpa using h.symm

lemma killed_weight_mass {δ t R : ℝ} (hδ : 0 ≤ δ) (ht : 0 < t) (hR : 0 < R) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (pKill 1 δ t R y) *
      ENNReal.ofReal (weight δ y) = ENNReal.ofReal (weight δ R) := by
  have hw := weight_pos hδ hR
  have hs : sFun 1 δ R ≠ 0 := by
    intro h
    rw [weight_eq_sFun, h, mul_zero] at hw
    exact lt_irrefl _ hw
  have he : ∀ y > 0, pKill 1 δ t R y * weight δ y = qKer 1 δ t R y * weight δ R := by
    intro y hy
    rw [weight_eq_sFun, weight_eq_sFun, qKer, if_neg hR.ne']
    field_simp
  have hq := qKer_mass δ (Real.toNNReal_pos.mpr ht) hR
  rw [Real.toNNReal_of_nonneg ht.le] at hq
  change (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (qKer 1 δ t R y)) = 1 at hq
  calc
    _ = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (qKer 1 δ t R y) *
        ENNReal.ofReal (weight δ R) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      rw [← ENNReal.ofReal_mul (pKill_uniform_bound δ ht hR hy).1, he y hy,
        ENNReal.ofReal_mul (qKer_nonneg (by norm_num) ht δ hR.le hy)]
    _ = _ := by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hq, one_mul]

theorem B1_Harmonic_of : CriticalFK.S31.B1_Harmonic := by
  intro δ hδ a _ T hT R hR
  rcases eq_or_lt_of_le hT with rfl | hT
  · rw [← integral_indicator (measurableSet_alive δ a a R)]
    calc
      _ = ∫ _w : MoT.HalfPath, weight δ R ∂brownLaw := by
        apply integral_congr_ae
        filter_upwards [ae_wiener_zero] with w hw
        have halive : w ∈ brownAlive δ a a R := by
          intro s hs
          have : s = a := le_antisymm hs.2 hs.1
          simpa [this, brownRho, hw] using hR
        rw [indicator_of_mem halive]
        simp [brownRho, hw]
      _ = weight δ R := by simp
  · rw [integral_eq_lintegral_of_nonneg_ae ?_
      (integrable_weight_rho δ a R T).restrict.aestronglyMeasurable,
      killed_lintegral hT hR (continuous_weight δ).measurable.ennreal_ofReal,
      killed_weight_mass hδ.1 (sub_pos.mpr hT) hR,
      ENNReal.toReal_ofReal (weight_bounds hδ.1 hR.le).1]
    filter_upwards [ae_restrict_mem (measurableSet_alive δ a T R)] with w hw
    exact (weight_bounds hδ.1 (hw T ⟨hT.le, le_rfl⟩).le).1

theorem B2_KilledDensity_of : CriticalFK.S31.B2_KilledDensity := by
  intro δ _ t ht R hR
  exact ⟨killed_map ht hR, fun y hy => pKill_uniform_bound δ ht hR hy⟩

end CriticalFK.P41
