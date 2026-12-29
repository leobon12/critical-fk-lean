import CriticalFK.S45StatementsCurve

/-!
# P300: compact sets which exhaust the half-plane
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint
open scoped ENNReal NNReal

namespace CriticalFK.P300

/-! ### Compact sets which exhaust the half-plane -/

/-- The part of the disk of radius `j` above height `1/(j+1)`. -/
def exh (j : ℕ) : Set ℂ := closedBall 0 j ∩ {z | 1 / ((j : ℝ) + 1) ≤ z.im}

theorem isCompact_exh (j : ℕ) : IsCompact (exh j) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

theorem exh_subset (j : ℕ) : exh j ⊆ IGBlueprint.H := fun z hz =>
  show (0 : ℝ) < z.im from lt_of_lt_of_le (by positivity) hz.2

theorem exists_exh {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ IGBlueprint.H) : ∃ j, K ⊆ exh j := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, empty_subset _⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
  have h0 : (0 : ℝ) < z₀.im := hKH hz₀
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨a, ha⟩ := exists_nat_ge R
  obtain ⟨b, hb⟩ := exists_nat_one_div_lt h0
  refine ⟨max a b, fun z hz => ⟨closedBall_subset_closedBall ?_ (hR hz), ?_⟩⟩
  · exact ha.trans (by exact_mod_cast le_max_left a b)
  · refine le_trans ?_ (hb.le.trans (hmin hz))
    have : (b : ℝ) ≤ (max a b : ℕ) := by exact_mod_cast le_max_right a b
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

end CriticalFK.P300
