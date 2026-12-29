import CriticalFK.P384Words
import CriticalFK.S19StatementsAnalytic2
import CriticalFK.P384Tree
import CriticalFK.P390Upper

/-! P384: U10.5-kernel and U10.5-telescope, page 174, without hypotheses. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P384
open F14 S19

theorem K_zero (p : ℕ) : K p 0 = 0 := by simp [K]

theorem K_sum (p : ℕ) : ∑' q : ℕ+, K p q = ∑' q, spineKernel p q := by
  simp only [← K_eq]
  rw [P390.tsum_nat_pnat, K_zero, zero_add]

theorem K_le_one (p : ℕ) : ∑' q : ℕ+, K p q ≤ 1 := by
  rw [K_sum]; exact spine_substochastic p

theorem volume_balance {p : ℕ} (hp : 0 < p) :
    meanVolume p = expectedExposed p + ∑' q : ℕ+, meanChildren p q * meanVolume q := by
  have h := expected_volume_balance p hp
  rw [P390.tsum_nat_pnat, mean_volume_zero, zero_mul, zero_add] at h
  rw [mean_eq, exposed_eq hp, ← h, add_comm]
  congr 1
  exact tsum_congr fun q => by rw [children_eq hp, mean_eq, mul_comm]

theorem killed_stochastic {Q : ℕ → ℕ → ℝ≥0∞} (hQ : ∀ p, ∑' q : ℕ+, Q p q ≤ 1) (p : ℕ) :
    ∑' q, killedTransition Q p q = 1 := by
  by_cases hp : p = 0
  · subst hp; simp [P390.killed_zero]
  · rw [P390.tsum_nat_pnat]
    have h1 : killedTransition Q p 0 = 1 - ∑' r : ℕ+, Q p r := by simp [killedTransition, hp]
    have h2 : ∀ r : ℕ+, killedTransition Q p r = Q p r := fun r => by
      simp [killedTransition, hp]
    simp only [h1, h2]
    exact tsub_add_cancel_of_le (hQ p)

/-- U10.5-kernel, page 174. -/
theorem U10_5_kernel_of : CriticalFK.S19.U10_5_kernel :=
  ⟨fun _ hp => volume_balance hp, fun p => ⟨K_zero p, K_le_one p⟩,
    fun p hp => by rw [K_sum]; exact spine_mass_lt_one p hp,
    treeLaw_prob word_eq, P390.spine_spec (killed_stochastic K_le_one),
    fun P _ => P390.spine_spec (P390.upper_stochastic K_le_one P)⟩

/-- U10.5-telescope, page 174. -/
theorem U10_5_telescope_of : CriticalFK.S19.U10_5_telescope :=
  ⟨child_telescope, fun p hp w z j => logarithmic_telescope p hp w z j⟩

end CriticalFK.P384
