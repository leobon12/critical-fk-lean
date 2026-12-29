import CriticalFK.P390Paths
import CriticalFK.P390Chain

/-! P390: the killed, upper-stopped chain is stochastic; its path measure. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P390
open S19

theorem tsum_nat_pnat (f : ℕ → ℝ≥0∞) : ∑' q, f q = f 0 + ∑' q : ℕ+, f q := by
  rw [tsum_eq_zero_add' ENNReal.summable, ← Equiv.pnatEquivNat.symm.tsum_eq]
  rfl

theorem killed_zero (Q : ℕ → ℕ → ℝ≥0∞) (q : ℕ) :
    killedTransition Q 0 q = if q = 0 then 1 else 0 := by simp [killedTransition]

theorem upper_zero (Q : ℕ → ℕ → ℝ≥0∞) (P : ℝ) (q : ℕ) :
    upperTransition Q P 0 q = if q = 0 then 1 else 0 := by
  by_cases hq : q = 0 <;> simp [upperTransition, killed_zero, hq]

theorem upper_pos (Q : ℕ → ℕ → ℝ≥0∞) (P : ℝ) (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) :
    upperTransition Q P p q = if (q : ℝ) ≤ P then Q p q else 0 := by
  simp [upperTransition, killedTransition, hp, hq]

theorem upper_kill (Q : ℕ → ℕ → ℝ≥0∞) (P : ℝ) (p : ℕ) (hp : p ≠ 0) :
    upperTransition Q P p 0 = (1 - ∑' r : ℕ+, Q p r) +
      ∑' r : ℕ+, if P < ((r : ℕ) : ℝ) then Q p r else 0 := by
  simp [upperTransition, killedTransition, hp]

theorem upper_stochastic {Q : ℕ → ℕ → ℝ≥0∞} (hQ : ∀ p, ∑' q : ℕ+, Q p q ≤ 1) (P : ℝ) (p : ℕ) :
    ∑' q, upperTransition Q P p q = 1 := by
  by_cases hp : p = 0
  · subst hp; simp [upper_zero]
  · rw [tsum_nat_pnat, upper_kill Q P p hp, add_assoc, ← ENNReal.tsum_add]
    have : ∀ r : ℕ+, ((if P < ((r : ℕ) : ℝ) then Q p r else 0) + upperTransition Q P p r) =
        Q p r := by
      intro r
      rw [upper_pos Q P p r hp r.ne_zero]
      by_cases h : P < ((r : ℕ) : ℝ)
      · simp [h, not_le.2 h]
      · simp [h, not_lt.1 h]
    simp only [this]
    exact tsub_add_cancel_of_le (hQ p)

theorem spine_spec {T : ℕ → ℕ → ℝ≥0∞} (hT : ∀ p, ∑' q, T p q = 1) (p : ℕ) :
    IsProbabilityMeasure (spineLaw T p) ∧ HasSpineCylinders T p (spineLaw T p) := by
  have h := exists_spine hT p
  rw [spineLaw, dite_eq_left h]
  exact h.choose_spec

/-- Mean of a function of the first states under the spine law. -/
theorem lintegral_spine {T : ℕ → ℕ → ℝ≥0∞} (hT : ∀ p, ∑' q, T p q = 1) (p n : ℕ)
    (F : List ℕ → ℝ≥0∞) : ∫⁻ x, F (pre n x) ∂ spineLaw T p = pathSum T n F p := by
  obtain ⟨h1, h2⟩ := spine_spec hT p
  exact lintegral_pre h2 n F

theorem pre_last (n : ℕ) (x : ℕ → ℕ) : (pre n x).getLastD 0 = x n := by
  simp [pre, List.range_succ]

theorem band_zero (P : ℝ) (k : ℕ) : ¬ InPerimeterBand P k 0 := by simp [InPerimeterBand]

end CriticalFK.P390
