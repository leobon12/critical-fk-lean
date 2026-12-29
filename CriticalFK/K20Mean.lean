import CriticalFK.K20Tapes
import CriticalFK.P2243Mean

noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2243
open I01

theorem shift_meas (a r : ℕ) : Measurable (shift a r) := by unfold shift; fun_prop

theorem moved_ac {n : ℕ} (b : Fin n) (L a r : ℕ) : (Measure.pi fun _ : Fin n => blockSeedsLaw).map (moved b L a r) ≪ Measure.pi fun _ : Fin n => blockSeedsLaw := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  rw [← funext (moved_min b L a r), Measure.map_apply (moved_measurable b L _ r) hS]
  have h := mean_of n b L r S hS
  rw [h0, mul_zero, Finset.sum_eq_zero_iff] at h
  exact h (min a r) (Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right a r)))

/-- In each block b with `q b = some (L,r)` the coordinate `showKey` of the rank L is shifted. -/
def shiftAll {n : ℕ} (q : Fin n → Option (ℕ × ℕ)) (a : ℕ) (w : Fin n → BlockSeeds) : Fin n → BlockSeeds := fun b i k =>
  match q b with
  | none => w b i k
  | some p => if i = p.1 ∧ k = showKey then shift a p.2 (w b i k) else w b i k

theorem shiftAll_measurable {n : ℕ} (q : Fin n → Option (ℕ × ℕ)) (a : ℕ) : Measurable (shiftAll q a) := by
  refine measurable_pi_iff.2 fun b => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
  have h0 : Measurable fun w : Fin n → BlockSeeds => w b i k := (measurable_pi_apply k).comp ((measurable_pi_apply i).comp (measurable_pi_apply b))
  unfold shiftAll
  cases q b with
  | none => exact h0
  | some p =>
    dsimp only
    split_ifs
    · exact (shift_meas a p.2).comp h0
    · exact h0

theorem shiftAll_ac {n : ℕ} (a : ℕ) (l : List (Fin n)) : ∀ q : Fin n → Option (ℕ × ℕ), (∀ b ∉ l, q b = none) →
    (Measure.pi fun _ : Fin n => blockSeedsLaw).map (shiftAll q a) ≪ Measure.pi fun _ : Fin n => blockSeedsLaw := by
  induction l with
  | nil =>
    intro q hq
    have e : shiftAll q a = id := by
      funext w b i k
      simp only [shiftAll, hq b (by simp), id]
    rw [e, Measure.map_id]
  | cons b l ih =>
    intro q hq
    have h1 := ih (Function.update q b none) fun b' hb' => by
      by_cases h : b' = b
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h]; exact hq b' (by simp [h, hb'])
    cases hb : q b with
    | none => rwa [show Function.update q b none = q by rw [← hb, Function.update_eq_self]] at h1
    | some p =>
      have e : shiftAll q a = moved b p.1 a p.2 ∘ shiftAll (Function.update q b none) a := by
        funext w b' i k
        by_cases h : b' = b
        · subst h
          simp only [shiftAll, hb, Function.comp, moved, Function.update_self, true_and]
        · simp only [shiftAll, Function.comp, moved, Function.update_of_ne h, h, false_and, if_false]
      rw [e, ← Measure.map_map (moved_measurable _ _ _ _) (shiftAll_measurable _ _)]
      exact (h1.map (moved_measurable _ _ _ _)).trans (moved_ac _ _ _ _)

end CriticalFK.P2243
namespace CriticalFK.K20
open I01 P2243

/-- The new tapes are the old ones with some coordinates shifted; for given atoms and given head the places are fixed. -/
theorem seeds_shifted (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    (fun b => actualBlockSeeds c b x P m) = shiftAll (fun b => (headSlot c b).map fun n => ((blockDisks (actualBlockAtom c b x P m)).length, firstRun (actualBlockAtom c b x P m) n))
      (panelHead x) fun b => plainSeeds c b x P m := by
  funext b i k
  change shownSeeds c b x P m i k = _
  cases h : headSlot c b with
  | none => rw [shown_none h]; simp only [shiftAll, h, Option.map_none]
  | some n => rw [shown_some h]; simp only [shiftAll, h, Option.map_some]

end CriticalFK.K20
