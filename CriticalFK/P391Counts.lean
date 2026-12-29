import CriticalFK.P391Bands
import CriticalFK.P391Parameters

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P391
open S19

/-- Uniform over every positive starting perimeter below the barrier. -/
lemma expected_band_counts {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ A > 0,
    ∀ P ≥ 1, ∀ p : ℕ, 0 < p → (p : ℝ) ≤ P → ∀ k : ℕ,
      (∫⁻ t, bandCount P k t ∂ treeLaw p) ≤
        ENNReal.ofReal (A * Real.exp ((2 + δ) * k)) := by
  obtain ⟨D, hD, hv⟩ := band_volume_ratio (half_pos hδ) (by linarith : δ / 2 ≤ 1)
  obtain ⟨E, hE, ht⟩ := tail_parameters (half_pos hδ)
  refine ⟨D * E, mul_pos hD hE, fun P hP p hp hpP k => ?_⟩
  obtain ⟨q, L, hq, hq1, hL, hratio, htail⟩ := ht P hP k
  have hmean := mean_visits_bound (spineLaw (upperTransition K P) p) P k hq hq1 hL (htail p hp hpP)
  calc
    _ ≤ ENNReal.ofReal (D * Real.exp ((2 + δ / 2) * k)) *
        (∫⁻ x, spineVisits P k x ∂ spineLaw (upperTransition K P) p) :=
      expected_count_bound hp hpP (hv hp hpP k)
    _ ≤ ENNReal.ofReal (D * Real.exp ((2 + δ / 2) * k)) *
        ENNReal.ofReal (E * Real.exp (δ / 2 * k)) :=
      mul_le_mul_of_nonneg_left (hmean.trans (ENNReal.ofReal_le_ofReal hratio)) zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc
        _ = D * E * (Real.exp ((2 + δ / 2) * k) * Real.exp (δ / 2 * k)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem ExpectedBandCounts_of : CriticalFK.S19.ExpectedBandCounts := by
  intro a b C ha hab hbC
  refine ⟨1, zero_lt_one, fun δ hδ => ?_⟩
  obtain ⟨A, hA, H⟩ := expected_band_counts hδ.1 hδ.2.le
  refine ⟨A, hA, Eventually.of_forall fun n p hp => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  have hB : 0 < S03.B n := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.1
    exact (mul_pos_iff_of_pos_left hb).mp (this.trans_le hp.2.2)
  have hpP : (p : ℝ) ≤ C * S03.B n := hp.2.2.trans (by gcongr)
  have hP : 1 ≤ C * S03.B n := (show (1 : ℝ) ≤ p by exact_mod_cast hp.1).trans hpP
  exact H _ hP p hp.1 hpP

end CriticalFK.P391
