import CriticalFK.P1726Core

/-! P1726: a caller at the root of a capped disk has the paths of the entry whose labels are its eligible entries. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1726
open I01 S03 S08 S48 P656 P657 P659 P842 P957 P1662

theorem run_labels {F : Filling} {J : JoinedDisk F.1 F.2} (hJ : joinedDisk F.2 = some J) (hp : 0 < F.1) {W : Set ℕ}
    {w u : Seeds} (hd : DenseSeeds w) (hn : (start J 0 0 W).eligible ≠ [])
    (hw : ∀ q : SeedKey, q.2.1 ≠ J.interior.key →
      w q = if q = (0, [], physicalLoopKey (ST1.representative J.sample.1) J.anchor) then 3/4 else u q)
    {σ : ℕ → ℕ} (hσ : ∀ m t, S48.entry (seeded J w) (start J 0 0 W) m = some t → σ m = J.interior.boundary.idxOf t) :
    run (seeded J w) (start J 0 0 W) = P1663.paths (P564.entryTree 2 F u (P1663.slotMode F.1 σ)) := by
  set d := start J 0 0 W with hdd
  set m := P1663.slotMode F.1 σ with hm
  set w' := P564.entryTape J u m with hw'
  have hlen : J.interior.boundary.length = F.1 := bd_length J
  have hnd := bd_nodup J
  have hsome : ∀ j, ∃ t, S48.entry (seeded J w) d j = some t ∧ t ∈ d.eligible := entry_some (x := seeded J w) hd d hn start_sub
  have hin : ∀ j, ∃ t ∈ d.eligible, S48.entry (seeded J w) d j = some t ∧ σ j < F.1 ∧ J.interior.boundary[σ j]? = some t := by
    intro j
    obtain ⟨t, h1, h2⟩ := hsome j
    have h3 := (mem_start.1 h2).1
    refine ⟨t, h2, h1, ?_, ?_⟩
    · have h4 := List.idxOf_lt_length_iff.2 h3
      rw [hσ j t h1]; omega
    · rw [hσ j t h1]; exact List.getElem?_idxOf h3
  have htree : P564.entryTree 2 F u m = callerTree (J.sample, w') (P564.entryCaller J w' m) 2 (pairAreaUnit 2) := by
    unfold P564.entryTree; rw [hJ]
  rw [htree, paths_run]
  have hc : P564.entryCaller J w' m =
      { disk := J.interior
        poolKey := [2]
        originalRim := J.interior.boundary ++ [8 * (ST4.size J.index : ℕ)]
        eligible := J.interior.boundary.filter fun a =>
          ∃ j r, m.2.2.1 j = .inr r ∧ ⌊r * F.1⌋₊ = J.interior.boundary.idxOf a
        sourceIndex := 0
        fresh := false
        positive := false } := rfl
  have hlab : ∀ j, m.2.2.1 j = .inr (if σ j < F.1 then (σ j : ℝ) / F.1 else 1) := fun _ => rfl
  have hp' : (0 : ℝ) < F.1 := by exact_mod_cast hp
  have hfl : ∀ j, ⌊(if σ j < F.1 then (σ j : ℝ) / F.1 else 1) * F.1⌋₊ = σ j := by
    intro j
    obtain ⟨-, -, -, h, -⟩ := hin j
    rw [ite_eq_left h, div_mul_cancel₀ _ hp'.ne', Nat.floor_natCast]
  have hel : (P564.entryCaller J w' m).eligible = d.eligible := by
    rw [hc]
    refine List.filter_congr fun a ha => ?_
    refine decide_eq_decide.2 ⟨?_, fun h => ?_⟩
    · rintro ⟨j, r, h1, h2⟩
      rw [hlab] at h1
      obtain rfl := Sum.inr.inj h1
      rw [hfl] at h2
      obtain ⟨t, ht, -, -, h3⟩ := hin j
      rw [h2, List.getElem?_idxOf ha] at h3
      exact (mem_start.1 (Option.some.inj h3 ▸ ht)).2
    · have ha' : a ∈ d.eligible := mem_start.2 ⟨ha, h⟩
      obtain ⟨j, hj⟩ := (P843.targetAt_hits (x := seeded J w) hd d (start_sub a ha')).nonempty
      have hj : d.targetAt (seeded J w) j = some a := hj
      let p := fun j => ∃ t, d.targetAt (seeded J w) j = some t ∧ t ∈ d.eligible
      have hjp : p j := ⟨a, hj, ha'⟩
      have h1 : S48.entry (seeded J w) d (Nat.count p j) = some a := by
        change d.targetAt (seeded J w) (Nat.nth p (Nat.count p j)) = _
        rw [Nat.nth_count hjp]; exact hj
      exact ⟨_, _, hlab (Nat.count p j), by rw [hfl]; exact hσ _ _ h1⟩
  refine run_swap (k := J.index) (s := J.sample) (w := w) (w' := w') (E := (· ∈ d.eligible)) (τ := d.targetAt (seeded J w))
    (D₀ := J.interior) ?_ ⟨rfl, hel, rfl, .inr ⟨fun _ h => h, fun _ => rfl, fun j => ?_⟩, .inl rfl⟩
  · intro q hq hq2
    rw [hw q hq, hw']
    unfold P564.entryTape
    by_cases h : q = (0, [], physicalLoopKey (ST1.representative J.sample.1) J.anchor)
    · rw [ite_eq_left h, ite_eq_left h]
      simp [hm, P1663.slotMode]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right fun h' => hq2 h'.2]
  · obtain ⟨t, -, h1, h2, h3⟩ := hin j
    change _ = S48.entry (seeded J w) d j
    rw [h1]
    have hrim : (P564.entryCaller J w' m).originalRim.length = F.1 + 1 := by rw [hc]; simp [hlen]
    refine (targetAt_slot (J.sample, w') (P564.entryCaller J w' m) (by omega) j).trans ?_
    rw [hrim]
    have h4 : targetSeed w' (P564.entryCaller J w' m).poolKey j = P564.labelSeed F.1 (m.2.2.1 j) := by
      rw [hw', hc]
      unfold targetSeed P564.entryTape
      rw [ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl, rfl⟩]
    change (P564.entryCaller J w' m).originalRim[slot (F.1 + 1) (targetSeed w' (P564.entryCaller J w' m).poolKey j)]? = _
    rw [h4, hlab, label_slot h2, hc]
    change (J.interior.boundary ++ _)[σ j]? = _
    rw [List.getElem?_append_left (by omega)]
    exact h3

end CriticalFK.P1726
