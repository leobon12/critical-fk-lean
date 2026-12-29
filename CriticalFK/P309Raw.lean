import CriticalFK.S13StatementsReference
import CriticalFK.P161Lists

/-! Exact normalization of the unconditioned words and designated runs. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.P309

lemma rawWordMass_cons {Step : Type*} (p : Step → ℝ≥0∞) (n : ℕ)
    (a : Step) (w : List Step) :
    S13.rawWordMass p (n + 1) (a :: w) = p a * S13.rawWordMass p n w := by
  classical
  by_cases h : w.length = n <;> simp [S13.rawWordMass, h]

lemma rawWordMass_sum {Step : Type*} (p : Step → ℝ≥0∞)
    (hp : ∑' a, p a = 1) (n : ℕ) :
    ∑' w : List Step, S13.rawWordMass p n w = 1 := by
  classical
  induction n with
  | zero =>
    rw [tsum_eq_single []]
    · exact S13.rawWordMass_empty p
    · intro w hw
      simp [S13.rawWordMass, hw]
  | succ n ih =>
    rw [P161.tsum_list_cons _ (by simp [S13.rawWordMass])]
    simp_rw [rawWordMass_cons, ENNReal.tsum_mul_left, ih, mul_one]
    exact hp

lemma geometricRunMass_sum : (∑' n : ℕ, S13.geometricRunMass n) = 1 := by
  change (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) = 1
  rw [ENNReal.tsum_geometric_add_one]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem D7_14_raw_of : CriticalFK.S13.D7_14_raw := by
  constructor
  · intro n
    exact rawWordMass_sum S13.geometricRunMass geometricRunMass_sum n
  · intro Step _ p hp n
    exact rawWordMass_sum p hp n

end CriticalFK.P309
