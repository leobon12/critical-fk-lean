import CriticalFK.P61PositiveUnit
import CriticalFK.P56Circles

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61
open S31

/-- The fully killed mean survives the limit: its good part is bounded in L2,
while the mean of its bad part can be made uniformly small. -/
theorem F2_PositiveProbability_from_inputs (hB : CriticalFK.S31.B1_Harmonic)
    (hC : CriticalFK.S31.C3_Domination) (hD : CriticalFK.S31.D2_BadMass)
    (hE : CriticalFK.S31.E5_WeightedJoint) : CriticalFK.S31.F2_PositiveProbability := by
  intro z r hr K hK hKD f hf hnz
  obtain ⟨M, hM⟩ := (hK.image f.continuous.abs).bddAbove
  let A := max M 0 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hfA : ∀ x, f x ≤ A := by
    intro x
    by_cases hx : x ∈ K
    · exact (le_abs_self _).trans ((hM (mem_image_of_mem _ hx)).trans (by dsimp [A]; linarith [le_max_left M 0]))
    · rw [P58.test_eq_zero hf hx]
      exact hA.le
  let g : C(ℂ, ℝ) := ⟨fun x => f x / A, f.continuous.div_const A⟩
  have hgs : tsupport g ⊆ tsupport f := by
    apply closure_mono
    intro x hx hzero
    apply hx
    change f x / A = 0
    rw [hzero, zero_div]
  have hgf : NonnegTest K g := ⟨hgs.trans hf.1, fun x => div_nonneg (hf.2 x) hA.le⟩
  have hg1 : ∀ x, g x ≤ 1 := fun x => (div_le_one hA).mpr (hfA x)
  have hgn : ∃ x, 0 < g x := by
    obtain ⟨x, hx⟩ := hnz
    exact ⟨x, div_pos hx hA⟩
  have hp := positive_unit_test P56.A2_BrownianSplitting_of P56.A3_Masses_of
    hB hC hD hE hr hK hKD hgf hg1 hgn
  apply hp.trans_le
  apply measure_mono
  intro h hh
  change 0 < ∫ x, f x / A ∂diskChaos z r h at hh
  rw [integral_div] at hh
  exact (div_pos_iff.mp hh).resolve_right (fun hc => (not_lt_of_gt hA) hc.2) |>.1

end CriticalFK.P61
