import CriticalFK.P1149Merge

/-! The merged list is valid, keeps every local signed count and enumerates
the supplied plane-supported collection. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1149
open S10 P1023 P1103

variable {p : Bool} {x : LocalSamples} {Γ : ST3.LoopCollection}

theorem occurs_iff (hv : ValidLocalWalls p x) (hc : CompatibleWalls x)
    {n m : ℕ} (h : n ≤ m) (W : S10.Wall) :
    Occurs (x n).2 W ↔ Occurs (x m).2 W ∧ W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) :=
  occurs_of_localWallCounting (hv m).1.2.1 (hv n).1.2.1 (hc n m h) W

theorem occurs_common (hv : ValidLocalWalls p x) (hc : CompatibleWalls x)
    {W V : S10.Wall} (hW : Occurs (merge x) W) (hV : Occurs (merge x) V) :
    ∃ n, Occurs (x n).2 W ∧ Occurs (x n).2 V := by
  obtain ⟨n, hn⟩ := occurs_merge.mp hW
  obtain ⟨m, hm⟩ := occurs_merge.mp hV
  exact ⟨max n m, ((occurs_iff hv hc (le_max_left n m) W).mp hn).1,
    ((occurs_iff hv hc (le_max_right n m) V).mp hm).1⟩

theorem merge_distinct (hv : ValidLocalWalls p x) (hc : CompatibleWalls x) :
    DistinctLoops (merge x) := by
  intro k l W V hk hl he
  obtain ⟨n, ⟨i, hi⟩, ⟨j, hj⟩⟩ := occurs_common hv hc ⟨k, hk⟩ ⟨l, hl⟩
  have hij := (hv n).1.2.1 i j W V hi hj he
  subst hij
  obtain rfl : W = V := Option.some.inj (hi.symm.trans hj)
  obtain ⟨hk1, hk2⟩ := merge_eq_some.mp hk
  obtain ⟨hl1, hl2⟩ := merge_eq_some.mp hl
  have h1 : k.unpair.1 = l.unpair.1 := by
    rcases lt_trichotomy k.unpair.1 l.unpair.1 with h | h | h
    · exact (hl2 _ h ⟨_, hk1⟩).elim
    · exact h
    · exact (hk2 _ h ⟨_, hl1⟩).elim
  have h2 : k.unpair.2 = l.unpair.2 := by
    rw [h1] at hk1
    exact (hv _).1.2.1 _ _ W W hk1 hl1 rfl
  rw [← Nat.pair_unpair k, ← Nat.pair_unpair l, h1, h2]

theorem occurs_local_iff (hv : ValidLocalWalls p x) (hc : CompatibleWalls x)
    (n : ℕ) (W : S10.Wall) :
    Occurs (x n).2 W ↔
      Occurs (merge x) W ∧ W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) := by
  refine ⟨fun h => ⟨occurs_merge.mpr ⟨n, h⟩, (hv n).2 W h⟩, ?_⟩
  rintro ⟨h, ht⟩
  obtain ⟨m, hm⟩ := occurs_merge.mp h
  rcases le_total n m with h | h
  · exact (occurs_iff hv hc h W).mpr ⟨hm, ht⟩
  · exact ((occurs_iff hv hc h W).mp hm).1

theorem merge_counting (hv : ValidLocalWalls p x) (hc : CompatibleWalls x) (n : ℕ) :
    P203.localWallCounting (S43.disk ((n : ℝ) + 1)) (merge x) =
      P203.wallCounting (x n).2 :=
  localWallCounting_eq (merge_distinct hv hc) (hv n).1.2.1
    (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball) (occurs_local_iff hv hc n)

/-- Multiplicity one exactly at the loops which occur in the window. -/
theorem multiplicity_window (hv : ValidLocalWalls p x)
    (hΓ : ∀ n, diskPart n Γ = localLoops x n) (n : ℕ) (L : ST3.NonconstantLoop)
    (hL : L.val.trace ⊆ S43.disk ((n : ℝ) + 1)) :
    (Γ.multiplicity L : ℕ∞) =
      if ∃ W, Occurs (x n).2 W ∧ W.loop = L.val then 1 else 0 := by
  have h1 : (diskPart n Γ).multiplicity L = Γ.multiplicity L := ite_eq_left hL
  rw [← h1, hΓ n, ← slots_encard (hv n).1.2.1]
  exact P203.valid_enumerates_unmarked (hv n).1 L

theorem merge_enumerates (hv : ValidLocalWalls p x) (hc : CompatibleWalls x)
    (hp : P38.PlaneSupported Γ) (hΓ : ∀ n, diskPart n Γ = localLoops x n) :
    Enumerates (merge x) Γ := by
  intro L
  rw [slots_encard (merge_distinct hv hc)]
  by_cases hL : ∃ n : ℕ, L.val.trace ⊆ S43.disk ((n : ℝ) + 1)
  · obtain ⟨n, hn⟩ := hL
    rw [multiplicity_window hv hΓ n L hn]
    refine if_congr (exists_congr fun W => ?_) rfl rfl
    rw [occurs_local_iff hv hc n W]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hn⟩, h.2⟩⟩
  · have hz : Γ.multiplicity L = 0 := by
      by_contra hz
      obtain ⟨R, hR⟩ := P38.loop_trace_bounded_in_plane (hp L hz)
      obtain ⟨n, hn⟩ := exists_nat_ge R
      exact hL ⟨n, hR.trans (P38.disk_mono (by linarith))⟩
    rw [hz, ite_eq_right, Nat.cast_zero]
    rintro ⟨W, hW, he⟩
    obtain ⟨n, hn⟩ := occurs_merge.mp hW
    exact hL ⟨n, he ▸ (hv n).2 W hn⟩

theorem merge_valid (hv : ValidLocalWalls p x) (hc : CompatibleWalls x)
    (he : Enumerates (merge x) Γ) : ValidSystem p (merge x) := by
  refine ⟨fun W hW => ?_, merge_distinct hv hc, fun ε hε => ?_, fun W V hW hV hne => ?_⟩
  · obtain ⟨n, hn⟩ := occurs_merge.mp hW
    exact (hv n).1.1 W hn
  · refine (P203.enumerates_finite_slots he ε hε).subset ?_
    rintro k ⟨W, hk, hW⟩
    simpa only [mem_ofPred_eq, P203.wallPoints, P12.Pointed.height_of, P12.loopWeight,
      selectedWall, hk, Option.getD_some] using hW
  · obtain ⟨n, hn, hm⟩ := occurs_common hv hc hW hV
    exact (hv n).1.2.2.2 W V hn hm hne

theorem Gap2_of : P1103.Gap2 := by
  refine ⟨merge, measurable_merge, fun p x Γ hv hc hp hΓ => ?_⟩
  have he := merge_enumerates hv hc hp hΓ
  refine ⟨merge_valid hv hc he, fun W hW hpole => ?_, merge_counting hv hc,
    P203.unmarked_eq_of_enumerates he⟩
  obtain ⟨n, hn⟩ := occurs_merge.mp hW
  obtain ⟨z, -, hz⟩ := (hv n).2 W hn hpole
  exact OnePoint.coe_ne_infty z hz

#print axioms Gap2_of

end CriticalFK.P1149
