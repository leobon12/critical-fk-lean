import CriticalFK.F10BarrierTaylor
import Mathlib.Tactic.GCongr

/-! The signed drift and quadratic remainder in the discrete barrier generator. -/
noncomputable section
open scoped BigOperators
namespace CriticalFK.F10

theorem relative_power_barrier_remainder {lambda K : ℝ}
    (hK : ∀ t : ℝ, |t| ≤ 1 / 2 →
      |(1 + t) ^ (-lambda) - 1 + lambda * t| ≤ K * t ^ 2)
    {x z : ℝ} (hx : 0 < x) (hz : |z| ≤ x / 2) :
    |(x + z) ^ (-lambda) / x ^ (-lambda) - 1 + lambda * (z / x)| ≤
      K * z ^ 2 / x ^ 2 := by
  have ht : |z / x| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hx, div_le_iff₀ hx]
    linarith
  have hpos : 0 < x + z := by have := (abs_le.mp hz).1; linarith
  have heq : (x + z) ^ (-lambda) / x ^ (-lambda) = (1 + z / x) ^ (-lambda) := by
    rw [← Real.div_rpow hpos.le hx.le]
    congr 1
    field_simp
  rw [heq]
  simpa [div_pow, mul_div_assoc] using hK (z / x) ht

theorem weighted_small_moves_remainder {α : Type*} (I : Finset α)
    (a z : α → ℝ) {lambda K x : ℝ} (ha : ∀ i ∈ I, 0 ≤ a i)
    (hx : 0 < x) (hz : ∀ i ∈ I, |z i| ≤ x / 2)
    (hK : ∀ t : ℝ, |t| ≤ 1 / 2 →
      |(1 + t) ^ (-lambda) - 1 + lambda * t| ≤ K * t ^ 2) :
    |∑ i ∈ I, a i * ((x + z i) ^ (-lambda) / x ^ (-lambda) - 1)| ≤
      |lambda| / x * |∑ i ∈ I, a i * z i| +
        K / x ^ 2 * ∑ i ∈ I, a i * (z i) ^ 2 := by
  let R : α → ℝ := fun i => (x + z i) ^ (-lambda) / x ^ (-lambda) - 1 + lambda * (z i / x)
  have hR : |∑ i ∈ I, a i * R i| ≤ K / x ^ 2 * ∑ i ∈ I, a i * (z i) ^ 2 := by
    calc
      _ ≤ ∑ i ∈ I, |a i * R i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I, a i * (K * (z i) ^ 2 / x ^ 2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (ha i hi)]
        exact mul_le_mul_of_nonneg_left (relative_power_barrier_remainder hK hx (hz i hi)) (ha i hi)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have heq : (∑ i ∈ I, a i * ((x + z i) ^ (-lambda) / x ^ (-lambda) - 1)) =
      (∑ i ∈ I, a i * R i) - (lambda / x) * ∑ i ∈ I, a i * z i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [R]
    ring
  rw [heq]
  calc
    _ ≤ |∑ i ∈ I, a i * R i| + |(lambda / x) * ∑ i ∈ I, a i * z i| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_div, abs_of_pos hx]
      linarith

theorem accelerated_small_moves_bound {α : Type*} (I : Finset α)
    (a z : α → ℝ) {lambda K x L D V : ℝ} (ha : ∀ i ∈ I, 0 ≤ a i)
    (hx : 0 < x) (hL : 0 < L) (hK0 : 0 ≤ K)
    (hz : ∀ i ∈ I, |z i| ≤ x / 2)
    (hK : ∀ t : ℝ, |t| ≤ 1 / 2 →
      |(1 + t) ^ (-lambda) - 1 + lambda * t| ≤ K * t ^ 2)
    (hdrift : |∑ i ∈ I, a i * z i| ≤ D)
    (hvariance : ∑ i ∈ I, a i * (z i) ^ 2 ≤ V) :
    (x / L) * |∑ i ∈ I, a i * ((x + z i) ^ (-lambda) / x ^ (-lambda) - 1)| ≤
      |lambda| * D / L + K * V / (x * L) := by
  have h := weighted_small_moves_remainder I a z ha hx hz hK
  calc
    _ ≤ (x / L) * (|lambda| / x * |∑ i ∈ I, a i * z i| +
        K / x ^ 2 * ∑ i ∈ I, a i * (z i) ^ 2) := by gcongr
    _ ≤ (x / L) * (|lambda| / x * D + K / x ^ 2 * V) := by gcongr
    _ = _ := by field_simp

end CriticalFK.F10
