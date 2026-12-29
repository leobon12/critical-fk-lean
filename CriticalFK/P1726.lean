import CriticalFK.P1726Law
import CriticalFK.P1663Plan

/-! P1726: `P1663.Gap2`: the paths of a query, and of a birth, are at most those of an entry with an independent uniform list. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1726
open I01 S03 S08 S48 P656 P657 P659 P842 P957 P1662

/-- A birth reads a start caller which has all slots. -/
theorem fresh_run {D : Filling} (J : JoinedDisk D.1 D.2) (v : Seeds) (b : Bool) :
    run (seeded J v) (freshCaller (seeded J v) J.interior b) =
      run (seeded J v) (start J (slot D.1 (sourceSeed v J.interior.key)) (slot D.1 (sourceSeed v J.interior.key)) univ) := by
  have h : freshCaller (seeded J v) J.interior b =
      {start J (slot D.1 (sourceSeed v J.interior.key)) (slot D.1 (sourceSeed v J.interior.key)) univ with
        fresh := true, positive := b} := by
    simp only [start, freshCaller, mem_univ, decide_true, List.filter_true]
    rfl
  rw [h]
  exact run_flags (x := seeded J v) _ _ _

theorem all_slots {k s : ℕ} : {t | t < k ∧ (t + s) % k ∈ (univ : Set ℕ)} = Iio k := by ext t; simp

/-- **The lemma of the plan.** -/
theorem Gap2_of : CriticalFK.P1663.Gap2 := by
  intro k hk B hB
  have h0 : 0 < k := by omega
  have hall : (Iio k).Nonempty := ⟨0, h0⟩
  refine ⟨fun q hq => ?_, fun m hm => ?_⟩
  · refine resample_entry hB h0 (T := fun x => P967.diskTree x.1 x.2 2 (pairAreaUnit 2) q)
      (P967.diskTree_measurable 2 (pairAreaUnit 2) q) (hq.imp fun _ h => h.1) fun a => ?_
    cases q with
    | zero =>
      refine ⟨slot k a, slot k a, univ, slot_lt h0 a, all_slots, fun r D J hD hJ u => ⟨_, fun _ _ => rfl, ?_⟩⟩
      subst hD
      have h1 := fresh_run J (glue J.interior.key (a, r) u) true
      rw [glue_source] at h1
      rw [← h1]
      change P1663.paths (diskFreshTree D.2 _ 2 _) = _
      unfold diskFreshTree
      rw [hJ]
      funext b
      unfold P1663.paths run
      dsimp only
      cases descendCaller (seeded J (glue J.interior.key (a, r) u))
        (freshCaller (seeded J (glue J.interior.key (a, r) u)) J.interior true) b <;> rfl
    | succ j =>
      refine ⟨0, slot k (diskEntryQuery j).1, {n | (diskEntryQuery j).Asks ((n : ℝ) / k)},
        slot_lt h0 _, rfl, fun r D J hD hJ u => ⟨_, fun _ _ => rfl, ?_⟩⟩
      subst hD
      have h1 : diskQueryCaller J (glue J.interior.key (a, r) u) (diskEntryQuery j) =
          {start J 0 (slot D.1 (diskEntryQuery j).1)
            {n | (diskEntryQuery j).Asks ((n : ℝ) / D.1)} with
            fresh := false, positive := true} := by
        simp only [diskQueryCaller, start, freshCaller, List.rotate_zero, mem_ofPred_eq, FanCaller.mk.injEq, true_and, and_true]
        rfl
      rw [← run_flags (x := seeded J (glue J.interior.key (a, r) u)) _ false true, ← h1]
      change P1663.paths (diskQueryTree D.2 _ 2 _ _) = _
      unfold diskQueryTree
      rw [hJ]
      funext b
      unfold P1663.paths run
      dsimp only
      cases descendCaller (seeded J (glue J.interior.key (a, r) u))
        (diskQueryCaller J (glue J.interior.key (a, r) u) (diskEntryQuery j)) b <;> rfl
  · refine resample_entry hB h0 (T := fun x => P564.entryTree 2 x.1 x.2 m)
      ((P564.entryTree_measurable 2).comp (measurable_id.prodMk measurable_const)) hall fun a => ?_
    refine ⟨slot k a, slot k a, univ, slot_lt h0 a, all_slots, fun r D J hD hJ u =>
      ⟨P564.entryTape J (glue J.interior.key (a, r) u) m, fun q hq => ?_, ?_⟩⟩
    · unfold P564.entryTape
      rw [ite_eq_right hq, ite_eq_right (by simp [hm])]
    · subst hD
      have h1 := fresh_run J (P564.entryTape J (glue J.interior.key (a, r) u) m) m.2.1.1
      have h2 : sourceSeed (P564.entryTape J (glue J.interior.key (a, r) u) m) J.interior.key = a := by
        refine Eq.trans ?_ (glue_source (z := (a, r)) (u := u) J.interior.key)
        simp [sourceSeed, P564.entryTape]
      rw [h2] at h1
      rw [← h1, ← paths_run _ _ (pairAreaUnit 2)]
      unfold P564.entryTree
      dsimp only
      rw [hJ]
      dsimp only
      unfold P564.entryCaller
      rw [ite_eq_left hm]

#print axioms Gap2_of
end CriticalFK.P1726
