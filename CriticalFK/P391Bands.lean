import CriticalFK.P391Volume
import CriticalFK.P390ManyToOne

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P391
open S19 F14

lemma band_volume_ratio {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D > 0, ∀ {p : ℕ} {P : ℝ}, 0 < p → (p : ℝ) ≤ P →
      ∀ k q, InPerimeterBand P k q →
        V p / V q ≤ D * Real.exp ((2 + ε) * k) := by
  obtain ⟨D, hD, hd⟩ := P385.volume_potter_of P384.U10_5_volume_of ε hε
  refine ⟨2 * D * Real.exp (2 + ε), by positivity, ?_⟩
  intro p P hp hpP k q hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.1
  have hP : 0 < P := hp0.trans_le hpP
  have hr : (p : ℝ) / q ≤ Real.exp (k + 1 : ℝ) := by
    apply (div_le_iff₀ hq0).mpr
    have hh := mul_le_mul_of_nonneg_left hq.2.1.le (Real.exp_pos (k + 1 : ℝ)).le
    rw [mul_left_comm, ← Real.exp_add] at hh
    simp only [add_neg_cancel, Real.exp_zero, mul_one] at hh
    exact hpP.trans hh
  have hpow (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 2 + ε) :
      ((p : ℝ) / q) ^ z ≤ Real.exp ((2 + ε) * (k + 1 : ℝ)) := by
    calc
      _ ≤ (Real.exp (k + 1 : ℝ)) ^ z := Real.rpow_le_rpow (by positivity) hr hz
      _ = Real.exp ((k + 1 : ℝ) * z) := (Real.exp_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ k by positivity])
  calc
    _ ≤ D * (((p : ℝ) / q) ^ (2 - ε) + ((p : ℝ) / q) ^ (2 + ε)) := hd q hq.1 p hp
    _ ≤ 2 * D * Real.exp ((2 + ε) * (k + 1 : ℝ)) := by
      nlinarith [hpow (2 - ε) (by linarith) (by linarith), hpow (2 + ε) (by linarith) le_rfl]
    _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring

lemma normalized_volume_bound {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {R : ℝ}
    (hr : V p / V q ≤ R) :
    1 ≤ ENNReal.ofReal R * (meanVolume q / meanVolume p) := by
  rw [← mul_div_assoc]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (mean_pos p hp).ne')
    (Or.inl (mean_finite p hp))).mpr
  simpa using volume_ratio hp hq hr

lemma count_le_weighted {p : ℕ} (hp : 0 < p) {P R : ℝ} {k : ℕ}
    (hr : ∀ q, InPerimeterBand P k q → V p / V q ≤ R) (t : RecursionTree) :
    bandCount P k t ≤ ENNReal.ofReal R * (weightedOccupation P k t / meanVolume p) := by
  simp only [bandCount, weightedOccupation, weightedLine, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro a
  split_ifs with ha
  · exact normalized_volume_bound hp ha.2.1 (hr _ ha.2)
  · simp

lemma expected_count_bound {p : ℕ} (hp : 0 < p) {P R : ℝ} (hpP : (p : ℝ) ≤ P) {k : ℕ}
    (hr : ∀ q, InPerimeterBand P k q → V p / V q ≤ R) :
    (∫⁻ t, bandCount P k t ∂ treeLaw p) ≤ ENNReal.ofReal R *
      ∫⁻ x, spineVisits P k x ∂ spineLaw (upperTransition K P) p := by
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal R * (weightedOccupation P k t / meanVolume p) ∂ treeLaw p :=
      lintegral_mono (count_le_weighted hp hr)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        (P390.U10_6_manytoone_of P384.U10_5_kernel_of P384.U10_5_volume_of p hp P hpP k).1]

lemma line_probability_bound {p : ℕ} (hp : 0 < p) {P R : ℝ} (hpP : (p : ℝ) ≤ P)
    {k m : ℕ} (hm : 0 < m)
    (hr : ∀ q, InPerimeterBand P k q → V p / V q ≤ R) :
    treeLaw p {t | ∃ a, FirstBandVisit P k m t a} ≤ ENNReal.ofReal R *
      spineLaw (upperTransition K P) p {x | (m : ℝ≥0∞) ≤ spineVisits P k x} := by
  rw [← (P390.U10_6_manytoone_of P384.U10_5_kernel_of P384.U10_5_volume_of p hp P hpP k).2 m hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_indicator_one (show MeasurableSet {t | ∃ a, FirstBandVisit P k m t a} from trivial)]
  apply lintegral_mono
  intro t
  by_cases ht : t ∈ {t | ∃ a, FirstBandVisit P k m t a}
  · rw [indicator_of_mem ht]
    obtain ⟨a, ha⟩ := ht
    calc
      1 ≤ ENNReal.ofReal R * (meanVolume (nodePerimeter t a) / meanVolume p) :=
        normalized_volume_bound hp ha.2.1.1 (hr _ ha.2.1)
      _ ≤ _ := by
        dsimp only
        apply mul_le_mul_of_nonneg_left _ zero_le
        apply ENNReal.div_le_div_right
        exact (ite_eq_left ha).symm.le.trans (ENNReal.le_tsum
          (f := fun a => if FirstBandVisit P k m t a then meanVolume (nodePerimeter t a) else 0) a)
  · rw [indicator_of_notMem ht]; exact zero_le

end CriticalFK.P391
