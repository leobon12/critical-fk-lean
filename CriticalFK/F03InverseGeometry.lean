import CriticalFK.F03InverseAnnulus

noncomputable section
open Real MeasureTheory Filter Set Metric
open scoped Topology

namespace CriticalFK.F03

lemma relative_disk_annulus {z w : ℂ} (h : ‖w - inverseCenter z‖ ≤ ‖inverseCenter z‖ / 2) :
    inverseAnnulus z w := by
  have hlo := norm_sub_norm_le (inverseCenter z) w
  have hhi := norm_sub_norm_le w (inverseCenter z)
  rw [norm_sub_rev] at hlo
  constructor <;> linarith [norm_nonneg (inverseCenter z)]

lemma sector_disk_slit {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    {b w : ℂ} (hb : b ∈ slitSector ε)
    (hw : ‖w - b‖ ≤ sectorConstant ε / 2 * ‖b‖) : w ∈ Complex.slitPlane := by
  by_contra h
  have hn : w.re ≤ 0 ∧ w.im = 0 := by
    change ¬ (0 < w.re ∨ w.im ≠ 0) at h
    push Not at h
    exact h
  have he : b + ((-w.re : ℝ) : ℂ) = b - w := by
    apply Complex.ext <;> simp [hn.2, sub_eq_add_neg]
  have hl := sector_norm_add_lower hε hεπ hb (neg_nonneg.mpr hn.1)
  rw [he, norm_sub_rev] at hl
  have hk := sectorConstant_pos hε hεπ
  have hbpos := norm_pos_iff.mpr hb.1
  have hp := mul_pos hk hbpos
  nlinarith [mul_nonneg hk.le (neg_nonneg.mpr hn.1)]

lemma logarithmic_ball_annulus {z w : ℂ} (hb : inverseCenter z ≠ 0)
    (hc : ‖logarithmicCenter z / inverseCenter z - 1‖ ≤ 1 / 8)
    (hw : w ∈ ball (logarithmicCenter z) (‖logarithmicCenter z‖ / 2)) :
    inverseAnnulus z w := by
  have hcb : ‖logarithmicCenter z - inverseCenter z‖ ≤ ‖inverseCenter z‖ / 8 := by
    have he : logarithmicCenter z / inverseCenter z - 1 =
        (logarithmicCenter z - inverseCenter z) / inverseCenter z := by field_simp
    rw [he, norm_div] at hc
    exact (div_le_iff₀ (norm_pos_iff.mpr hb)).mp hc |>.trans_eq (by ring)
  have hcn := norm_sub_norm_le (logarithmicCenter z) (inverseCenter z)
  have hdist := norm_add_le (w - logarithmicCenter z)
    (logarithmicCenter z - inverseCenter z)
  rw [sub_add_sub_cancel] at hdist
  have hw' : ‖w - logarithmicCenter z‖ < ‖logarithmicCenter z‖ / 2 := by
    simpa only [mem_ball, dist_eq_norm] using hw
  have hlo := norm_sub_norm_le (inverseCenter z) w
  have hhi := norm_sub_norm_le w (inverseCenter z)
  rw [norm_sub_rev] at hlo
  constructor <;> linarith [norm_nonneg (inverseCenter z)]

lemma small_relative_disk_logarithmic_ball {z w : ℂ} (hb : inverseCenter z ≠ 0)
    (hc : ‖logarithmicCenter z / inverseCenter z - 1‖ ≤ 1 / 8)
    (hw : ‖w - inverseCenter z‖ < ‖inverseCenter z‖ / 4) :
    w ∈ ball (logarithmicCenter z) (‖logarithmicCenter z‖ / 2) := by
  have hcb : ‖logarithmicCenter z - inverseCenter z‖ ≤ ‖inverseCenter z‖ / 8 := by
    have he : logarithmicCenter z / inverseCenter z - 1 =
        (logarithmicCenter z - inverseCenter z) / inverseCenter z := by field_simp
    rw [he, norm_div] at hc
    exact (div_le_iff₀ (norm_pos_iff.mpr hb)).mp hc |>.trans_eq (by ring)
  have hcn := norm_sub_norm_le (inverseCenter z) (logarithmicCenter z)
  rw [norm_sub_rev] at hcn
  have hdist := norm_add_le (w - inverseCenter z)
    (inverseCenter z - logarithmicCenter z)
  rw [sub_add_sub_cancel, norm_sub_rev (inverseCenter z)] at hdist
  rw [mem_ball, dist_eq_norm]
  linarith [norm_pos_iff.mpr hb]

end CriticalFK.F03
