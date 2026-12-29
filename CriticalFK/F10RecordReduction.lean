import CriticalFK.F10FiniteMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The first-descent and nonnegative optional-sampling parts of Lemma 11.6.
The analytic superharmonic inequality is displayed as a hypothesis of the helper
lemmas; this file does not assert that it has been proved for `rawWeight`. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

@[simp] theorem partialSum_zero {n : ℕ} (v : Fin n → ℤ) : partialSum v 0 = 0 := by
  simp [partialSum]

/-- A record in the target band is exactly a nonnegative first landing when the
walk starts at `x+w` and is stopped at height `2w`. This is pathwise, so the
segment's stopping rule can be discarded for the necessary event. -/
theorem recordIn_iff_first_descent {n : ℕ} (v : Fin n → ℤ)
    (x w : ℝ) (hxw : w < x) :
    recordIn v x w ↔
      ∃ t : ℕ, 0 < t ∧ t ≤ n ∧
        0 ≤ x + w + (partialSum v t : ℝ) ∧
        x + w + (partialSum v t : ℝ) ≤ 2 * w ∧
        ∀ u : ℕ, u < t → 2 * w < x + w + (partialSum v u : ℝ) := by
  classical
  constructor
  · rintro ⟨t, ht0, htn, hrec, hlo, hhi⟩
    have hex : ∃ u : ℕ, u ≤ t ∧ x + w + (partialSum v u : ℝ) ≤ 2 * w :=
      ⟨t, le_rfl, by linarith⟩
    let u := Nat.find hex
    have hu := Nat.find_spec hex
    change u ≤ t ∧ x + w + (partialSum v u : ℝ) ≤ 2 * w at hu
    have hu0 : 0 < u := by
      by_contra h
      have : u = 0 := by omega
      simp [this] at hu
      linarith
    refine ⟨u, hu0, hu.1.trans htn, ?_, hu.2, ?_⟩
    · rcases lt_or_eq_of_le hu.1 with hut | hut
      · have hh : (partialSum v t : ℝ) < (partialSum v u : ℝ) := by
          exact_mod_cast hrec u hut
        linarith
      · rw [hut]
        linarith
    · intro a hau
      have ha := Nat.find_min hex hau
      have hat : a ≤ t := by omega
      exact lt_of_not_ge fun h => ha ⟨hat, h⟩
  · rintro ⟨t, ht0, htn, hlo, hhi, hfirst⟩
    refine ⟨t, ht0, htn, ?_, by linarith, by linarith⟩
    intro u hut
    have hu := hfirst u hut
    have : (partialSum v t : ℝ) < (partialSum v u : ℝ) := by linarith
    exact_mod_cast this

/-- Killed first-landing mass by time `n`. Landing below zero is a failure;
landing in `[0,b]` is a success; above `b`, take another increment. -/
def firstLandingMass (q : ℤ → ℝ≥0∞) (b : ℤ) : ℕ → ℤ → ℝ≥0∞
  | 0, s => if s ≤ b ∧ 0 ≤ s then 1 else 0
  | n + 1, s => if s ≤ b then (if 0 ≤ s then 1 else 0)
      else ∑' z : ℤ, q z * firstLandingMass q b n (s + z)

/-- Nonnegative optional sampling proved directly on the countable kernel.
There is no finite-expectation or bounded-stopping-time assumption. -/
theorem firstLandingMass_barrier_bound (q F : ℤ → ℝ≥0∞) (b : ℤ) (c : ℝ≥0∞)
    (hboundary : ∀ s : ℤ, 0 ≤ s → s ≤ b → c ≤ F s)
    (hsuper : ∀ s : ℤ, b < s → (∑' z : ℤ, q z * F (s + z)) ≤ F s)
    (n : ℕ) (s : ℤ) : c * firstLandingMass q b n s ≤ F s := by
  induction n generalizing s with
  | zero =>
    simp only [firstLandingMass]
    split_ifs with h
    · simpa using hboundary s h.2 h.1
    · simp
  | succ n ih =>
    simp only [firstLandingMass]
    split_ifs with hsb hs
    · simpa using hboundary s hs hsb
    · simp
    · rw [← ENNReal.tsum_mul_left]
      calc
        (∑' z : ℤ, c * (q z * firstLandingMass q b n (s + z))) ≤
            ∑' z : ℤ, q z * F (s + z) := by
          apply ENNReal.tsum_le_tsum
          intro z
          rw [mul_left_comm]
          simpa only [mul_comm] using mul_le_mul_left (ih (s + z)) (q z)
        _ ≤ F s := hsuper s (lt_of_not_ge hsb)

/-- Taking the supremum over all finite horizons requires no integrability. -/
theorem firstLandingMass_iSup_barrier_bound (q F : ℤ → ℝ≥0∞) (b : ℤ) (c : ℝ≥0∞)
    (hboundary : ∀ s : ℤ, 0 ≤ s → s ≤ b → c ≤ F s)
    (hsuper : ∀ s : ℤ, b < s → (∑' z : ℤ, q z * F (s + z)) ≤ F s)
    (s : ℤ) : c * (⨆ n, firstLandingMass q b n s) ≤ F s := by
  rw [ENNReal.mul_iSup]
  exact iSup_le fun n => firstLandingMass_barrier_bound q F b c hboundary hsuper n s

/-- The record barrier decreases on the nonnegative half-line. -/
theorem recordBarrier_antitone {lambda : ℝ} (hlambda : 0 ≤ lambda)
    {s t : ℤ} (hs : 0 ≤ s) (hst : s ≤ t) :
    recordBarrier lambda t ≤ recordBarrier lambda s := by
  simp only [recordBarrier, if_pos hs, if_pos (hs.trans hst)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_nonpos
  · have : (0 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  · have : (s : ℝ) ≤ t := by exact_mod_cast hst
    linarith
  · linarith

/-- Optional sampling with the precise barrier used in the paper. -/
theorem firstLandingMass_le_barrier_ratio (q : ℤ → ℝ≥0∞)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) {b : ℤ} (hb : 0 ≤ b)
    (hsuper : ∀ s : ℤ, b < s →
      (∑' z : ℤ, q z * recordBarrier lambda (s + z)) ≤ recordBarrier lambda s)
    (s : ℤ) :
    (⨆ n, firstLandingMass q b n s) ≤ recordBarrier lambda s / recordBarrier lambda b := by
  have hbpos : 0 < recordBarrier lambda b := by
    simp only [recordBarrier, if_pos hb, ENNReal.ofReal_pos]
    apply Real.rpow_pos_of_pos
    have : (0 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  apply (ENNReal.le_div_iff_mul_le (Or.inl hbpos.ne') (Or.inl ?_)).2
  · rw [mul_comm]
    apply firstLandingMass_iSup_barrier_bound
    · intro t ht htb
      exact recordBarrier_antitone hlambda ht htb
    · exact hsuper
  · simp [recordBarrier, hb]

#print axioms recordIn_iff_first_descent
#print axioms firstLandingMass_le_barrier_ratio
end CriticalFK.F10
