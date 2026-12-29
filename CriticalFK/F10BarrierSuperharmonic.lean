import CriticalFK.F10BarrierPairing
import CriticalFK.F10CauchySign
import CriticalFK.F10RealRecords

/-! Eventual superharmonicity for the actual raw increment law. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace CriticalFK.F10

def pairedBarrierSum (lambda : ℝ) (N : ℕ) : ℝ :=
  (∑' n : ℕ, (rawWeight (-(n : ℤ))).toReal * symmetricBarrierKernel lambda ((n : ℝ) / N)) +
    ∑' n : ℕ, asymmetricBarrierTerm lambda N n

theorem pairedBarrierSum_limit {lambda : ℝ} (hl : 0 ≤ lambda) (hlh : lambda < 1 / 2) :
    Tendsto (fun N : ℕ => ((N : ℝ) / Real.log N) * pairedBarrierSum lambda N) atTop
      (𝓝 ((2 / Real.pi ^ 2) * ∫ t in Ioi (0 : ℝ), symmetricBarrierKernel lambda t / t ^ 2)) := by
  have hs := symmetric_barrier_generator_limit
    (fun n => (rawWeight (-(n : ℤ))).toReal) rawWeight_negative_summable
    (fun _ => ENNReal.toReal_nonneg) hl (by linarith : lambda < 1)
    rawWeight_negative_asymptotic_unshifted
  have ha := asymmetric_barrier_generator_limit hl (by linarith : lambda ≤ 1)
  simpa only [pairedBarrierSum, mul_add, add_zero] using hs.add ha

theorem pairedBarrierSum_eventually_negative {lambda : ℝ} (hl : 0 ≤ lambda)
    (hlh : lambda < 1 / 2) : ∀ᶠ N : ℕ in atTop, pairedBarrierSum lambda N < 0 := by
  have hneg : (2 / Real.pi ^ 2) *
      (∫ t in Ioi (0 : ℝ), symmetricBarrierKernel lambda t / t ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (cauchyKernel_integral_negative hl hlh)
  have he := (pairedBarrierSum_limit hl hlh).eventually (eventually_lt_nhds hneg)
  filter_upwards [he, eventually_ge_atTop 2] with N hN hN2
  have hpos : 0 < (N : ℝ) / Real.log N := by
    have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    exact div_pos (by linarith) (Real.log_pos hn)
  nlinarith

/-- The analytic input in the proof of Lemma 11.6, with the exact killed barrier. -/
theorem eventual_recordBarrier_superharmonic (lambda : ℝ) (hlambda : 0 < lambda)
    (hlambda_half : lambda < 1 / 2) :
    ∃ S : ℤ, 1 ≤ S ∧ ∀ s : ℤ, S ≤ s →
      (∑' z : ℤ, rawWeight z * recordBarrier lambda (s + z)) ≤
        recordBarrier lambda s := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (pairedBarrierSum_eventually_negative hlambda.le hlambda_half)
  refine ⟨(max N₀ 2 : ℕ), by exact_mod_cast (show 1 ≤ max N₀ 2 by omega), ?_⟩
  intro s hs
  have hs0 : 0 ≤ s := by omega
  let N := s.toNat + 1
  have hN : 0 < N := by dsimp [N]; omega
  have hNe : (N : ℤ) - 1 = s := by simp [N, Int.toNat_of_nonneg hs0]
  have hNge : N₀ ≤ N := by
    have hsc : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs0
    dsimp [N]
    omega
  apply barrier_superharmonic_of_real_generator hlambda.le
  rw [← hNe, real_barrier_generator_paired hlambda.le (by linarith : lambda ≤ 1) hN]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by positivity) _)
    (hN₀ N hNge).le

/-- Lemma 11.6 for a single target depth. -/
theorem descending_record_bound (lambda : ℝ) (hlambda : 0 < lambda)
    (hlambda_half : lambda < 1 / 2) :
    ∃ C W : ℝ, 0 < C ∧ 1 ≤ W ∧ ∀ x w : ℝ, W ≤ w → 4 * w ≤ x →
      recordMass x w ≤ ENNReal.ofReal (C * (w / x) ^ lambda) :=
  descending_record_bound_from_eventual_superharmonic hlambda.le
    (eventual_recordBarrier_superharmonic lambda hlambda hlambda_half)

#print axioms eventual_recordBarrier_superharmonic
#print axioms descending_record_bound
end CriticalFK.F10
