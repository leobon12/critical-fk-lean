import CriticalFK.F10TruncatedRange
import CriticalFK.F10TailSupremum

/-! The two alternatives in the endpoint-range estimate. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

theorem raw_pointMass_range_cutoff {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ θ : ℝ, |θ| ≤ 1 / N →
      (∑' z : ℤ, truncatedWeight N z * ENNReal.ofReal (Real.exp (θ * z))) ≤ ENNReal.ofReal (Real.exp K))
    (m n : ℕ) (y : ℤ) {H : ℝ} (hH : 0 ≤ H) (B Q : ℝ≥0∞)
    (hleft : ∀ z : ℤ, wordMass rawWeight m (fun v => partialSum v m = z) ≤ B)
    (hright : ∀ z : ℤ, wordMass rawWeight n (fun v => partialSum v n = z) ≤ B)
    (hq : ∀ z : ℤ, (N : ℝ) < |(z : ℝ)| → rawWeight z ≤ Q) :
    wordMass rawWeight (m + n) (fun v => partialSum v (m + n) = y ∧ 4 * H < oscillation v) ≤
      ((m + n : ℕ) : ℝ≥0∞) * Q +
        4 * B * ENNReal.ofReal (Real.exp (((m + n : ℕ) : ℝ) * K - H / N)) := by
  classical
  let E := fun v : Fin (m + n) → ℤ => partialSum v (m + n) = y ∧ 4 * H < oscillation v
  let L := fun v : Fin (m + n) → ℤ => partialSum v (m + n) = y ∧ ∃ i, (N : ℝ) < |(v i : ℝ)|
  let T := fun v : Fin (m + n) → ℤ => E v ∧ ∀ i, (v i).natAbs ≤ N
  have hsub : ∀ v, E v → L v ∨ T v := by
    intro v hv
    by_cases h : ∃ i, (N : ℝ) < |(v i : ℝ)|
    · exact Or.inl ⟨hv.1, h⟩
    · right
      refine ⟨hv, ?_⟩
      intro i
      have hi : |(v i : ℝ)| ≤ N := le_of_not_gt (fun hi => h ⟨i, hi⟩)
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hi
      exact_mod_cast hi
  calc
    _ ≤ wordMass rawWeight (m + n) (fun v => L v ∨ T v) := wordMass_mono _ _ _ _ hsub
    _ ≤ wordMass rawWeight (m + n) L + wordMass rawWeight (m + n) T := wordMass_or_le _ _ _ _
    _ = wordMass rawWeight (m + n) L + wordMass (truncatedWeight N) (m + n) E := by
      rw [wordMass_truncated]
    _ ≤ _ := add_le_add (point_mass_large_move rawWeight rawWeight_sum N Q hq (m + n) y)
      (truncated_pointMass_range hN hK hm m n y hH B hleft hright)

end CriticalFK.F10
