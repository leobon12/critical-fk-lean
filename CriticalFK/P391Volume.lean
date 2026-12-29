import CriticalFK.P385Potter
import CriticalFK.P384Volume
import CriticalFK.P384Kernel
import CriticalFK.P390FirstHit

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P391
open S19

lemma volume_pos (p : ℕ) (hp : 0 < p) : 0 < V p :=
  P385.volume_pos P384.U10_5_volume_of p hp

lemma mean_pos (p : ℕ) (hp : 0 < p) : 0 < meanVolume p :=
  (P384.U10_5_volume_of.2.1 p hp).1

lemma mean_finite (p : ℕ) (hp : 0 < p) : meanVolume p ≠ ∞ :=
  (P384.U10_5_volume_of.2.1 p hp).2.ne

lemma mean_ofReal (p : ℕ) (hp : 0 < p) : ENNReal.ofReal (V p) = meanVolume p :=
  ENNReal.ofReal_toReal (mean_finite p hp)

lemma volume_ratio {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {R : ℝ}
    (h : V p / V q ≤ R) : meanVolume p ≤ ENNReal.ofReal R * meanVolume q := by
  have hr : 0 ≤ R := (div_pos (volume_pos p hp) (volume_pos q hq)).le.trans h
  have := ENNReal.ofReal_le_ofReal ((div_le_iff₀ (volume_pos q hq)).mp h)
  simpa only [ENNReal.ofReal_mul hr, mean_ofReal p hp, mean_ofReal q hq] using this

lemma small_volume_ratio : ∃ D > 0, ∀ p q : ℕ, 0 < p → p ≤ q →
    V p / V q ≤ D * ((p : ℝ) / q) := by
  obtain ⟨D, hD, hd⟩ := P385.volume_potter_of P384.U10_5_volume_of 1 zero_lt_one
  refine ⟨2 * D, by positivity, fun p q hp hpq => ?_⟩
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hr0 : 0 ≤ (p : ℝ) / q := by positivity
  have hr1 : (p : ℝ) / q ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hpq)
  have hh := hd q hq p hp
  norm_num [Real.rpow_natCast] at hh
  have hpow : ((p : ℝ) / q) ^ 3 ≤ (p : ℝ) / q := by
    nlinarith [sq_nonneg ((p : ℝ) / q), mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  nlinarith

/-- A global bound is enough; no limiting or monotonicity claim for volume is needed. -/
theorem CrossingTight_of : CriticalFK.S19.CrossingTight := by
  obtain ⟨D, hD, hd⟩ := small_volume_ratio
  intro a b ha hab η hη
  have hb : 0 < b := ha.trans_le hab
  refine ⟨b + D * b / η + 1, by have := div_pos (mul_pos hD hb) hη; linarith, fun C hC => ?_⟩
  refine Eventually.of_forall fun n p hp => ?_
  have hB : 0 < S03.B n := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.1
    have : 0 < b * S03.B n := this.trans_le hp.2.2
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hCb : b < C := by have := div_pos (mul_pos hD hb) hη; linarith
  have hC0 : 0 < C := hb.trans hCb
  have hpP : (p : ℝ) ≤ C * S03.B n := hp.2.2.trans (by gcongr)
  have hfirst := (P390.U10_6_firsthit_of P384.U10_5_kernel_of
    P384.U10_5_volume_of p hp.1 _ hpP).2
  apply hfirst.trans
  apply (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
    (Or.inr (ENNReal.ofReal_pos.mpr hη).ne')).mpr
  rw [mul_comm]
  apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top).mp
  apply le_iInf
  intro q
  have hqp : p ≤ q.val := by exact_mod_cast hpP.trans q.property.le
  have hq : 0 < q.val := lt_of_lt_of_le hp.1 hqp
  apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top).mpr
  rw [mul_comm]
  apply volume_ratio hp.1 hq
  have hr : (p : ℝ) / q.val ≤ b / C := by
    apply (div_le_div_iff₀ (by positivity) hC0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hp.2.2 hC0.le,
      mul_le_mul_of_nonneg_left q.property.le hb.le]
  have hbound : D * (b / C) ≤ η := by
    have : D * b ≤ η * C := by
      have hh := (div_le_iff₀ hη).mp (show D * b / η ≤ C by linarith)
      nlinarith
    simpa only [mul_div_assoc] using (div_le_iff₀ hC0).mpr this
  exact (hd p q.val hp.1 hqp).trans ((mul_le_mul_of_nonneg_left hr hD.le).trans hbound)

end CriticalFK.P391
