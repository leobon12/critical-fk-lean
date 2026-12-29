import CriticalFK.P586Witness
import CriticalFK.P395Lift

noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace CriticalFK.P586
open I01

/-- Support of the lifted tuple uses only its explicit sampling kernel. -/
theorem lifted_candidates (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (n : ℕ) :
    ∀ᵐ x ∂S20.liftedLaw c (helperExperiment c buffers s interval) n,
      ∀ a, x.2 a ∈ mainCandidates c (s n) (interval n) := by
  rw [ae_iff, S20.liftedLaw, S20.badAddressLift,
    Measure.bind_apply .of_discrete (measurable_of_countable _).aemeasurable]
  apply (lintegral_eq_zero_iff' (measurable_of_countable _).aemeasurable).mpr
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [Measure.map_apply measurable_prodMk_left .of_discrete, P395.tupleUniform_eq,
    withDensity_apply _ .of_discrete, ← lintegral_indicator .of_discrete]
  apply (lintegral_eq_zero_iff' (measurable_of_countable _).aemeasurable).mpr
  refine Eventually.of_forall fun t => ?_
  by_cases ht : ∀ a, t a ∈ mainCandidates c (s n) (interval n)
  · exact indicator_of_notMem (not_not.mpr ht) _
  · rw [indicator_of_mem ht]
    have hb : ¬ ∀ a, t a ∈ (helperExperiment c buffers s interval).bad n x := by
      intro h
      exact ht (fun a => mainBad_candidates _ _ _ _ _ (h a))
    simp [P395.tupleDensity, hb]

theorem candidate_bounds (c : S20.ScaleParameters) (s : S20.LargeParameters)
    (interval : ℕ) {t : ℤ} (ht : t ∈ mainCandidates c s interval) :
    0 ≤ t ∧ (t : ℝ) ≤ s.T := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
  refine ⟨Int.natCast_nonneg _,?_⟩
  have h := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  change (k : ℝ) ≤ (F14.segmentBudget s.p : ℝ)
  exact_mod_cast Nat.le_of_lt_succ h

theorem time_pos (s : S20.LargeParameters) : 0 < s.T := by
  change (0 : ℝ) < (max 1 ⌊F14.timeUnit s.p⌋₊ : ℕ)
  exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))

end CriticalFK.P586
