import CriticalFK.P2243Text

/-! P2243, Way B: the shift of one coordinate of the tapes, typed. (Light file: it stands in front of all laws of the private tapes.) -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2243
open I01

/-- The tapes w with the coordinate `showKey` of the rank L of the block b shifted. -/
def moved {n : ℕ} (b : Fin n) (L a r : ℕ) (w : Fin n → BlockSeeds) : Fin n → BlockSeeds := fun b' i k =>
  if b' = b ∧ i = L ∧ k = showKey then shift a r (w b' i k) else w b' i k

/-- The mean of the laws of the shifted tapes is the law of the tapes. -/
def Mean : Prop := ∀ (n : ℕ) (b : Fin n) (L r : ℕ) (S : Set (Fin n → BlockSeeds)), MeasurableSet S →
  ∑ a ∈ Finset.range (r + 1), (Measure.pi fun _ : Fin n => blockSeedsLaw) {w | moved b L a r w ∈ S} = ((r + 1 : ℕ) : ℝ≥0∞) * (Measure.pi fun _ : Fin n => blockSeedsLaw) S

theorem moved_measurable {n : ℕ} (b : Fin n) (L a r : ℕ) : Measurable (moved b L a r : (Fin n → BlockSeeds) → _) := by
  refine measurable_pi_iff.2 fun b' => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun q => ?_
  have h0 : Measurable fun w : Fin n → BlockSeeds => w b' i q := (measurable_pi_apply q).comp ((measurable_pi_apply i).comp (measurable_pi_apply b'))
  unfold moved
  split_ifs
  · exact (show Measurable (shift a r) by unfold shift; fun_prop).comp h0
  · exact h0

theorem moved_min {n : ℕ} (b : Fin n) (L a r : ℕ) (w : Fin n → BlockSeeds) : moved b L (min a r) r w = moved b L a r w := by
  unfold moved shift
  simp only [min_assoc, min_self]

end CriticalFK.P2243
