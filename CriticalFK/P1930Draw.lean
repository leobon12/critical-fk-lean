import CriticalFK.P1488Plan
import CriticalFK.P1281

/-! P1930, drawing of an ordinary sample: the targeted explorations are runs of splittings, the last polygon is the
survivor, and a disk read from another slot has the same cell, the same flags and the same slots, turned. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1930
open I01 S03 ST1 P490 P506 P579 P1487 P1488

variable {n : ℕ+} {M : ST1.Decorated n}

theorem target_splits {T C N : S08.Filling} {coin : Bool} {x : ℕ} {g : F14.Step} (h : TargetSplit T coin x g C N) :
    Splits T g C N := by
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    injection h3 with _ h3
    exact ⟨h3, h1, h2⟩
  · obtain ⟨D, h1, h2, h3, h4, -⟩ := h
    injection h4 with _ h4
    exact ⟨h4, D, h1, h2, h3⟩
  · obtain ⟨-, -, -, E, h1, h2⟩ := h
    exact ⟨E, h1, h2⟩

theorem targeted_runs (fuel : ℕ) : ∀ (T : S08.Filling) (x : ℕ) (coins : List Bool),
    Runs T (targetedSteps fuel T x coins).1 (targetedSteps fuel T x coins).2 := by
  have hnil : ∀ T : S08.Filling, Runs T [] T := fun T => .nil T T rfl (reroot_refl _)
  induction fuel with
  | zero => intro T x coins; exact hnil T
  | succ fuel ih =>
    intro T x coins
    unfold targetedSteps
    split_ifs with h
    · dsimp only
      split
      · exact .cons _ _ _ _ _ _ (target_splits h.choose_spec) (ih _ _ _)
      · exact hnil T
    · exact hnil T

theorem trace_runs (T : S08.Filling) (x : ℕ) (coins : List Bool) :
    Runs T (targetedTrace T x coins).steps (targetedTrace T x coins).survivor := targeted_runs _ _ _ _

theorem nil_eq {F S : S08.Filling} (h : F.1 = S.1) (hr : IsReroot (h ▸ F.2) S.2 0) : F = S := by
  rcases F with ⟨p, D⟩
  rcases S with ⟨q, S⟩
  dsimp only at h
  subst h
  exact congrArg (Sigma.mk p) (P503.isReroot_unique (reroot_refl D) hr)

theorem last_filling (l : List (F14.Step × S08.Filling)) : ∀ (T : EmbeddedDisk M) (S : S08.Filling),
    DiskGeometry T → Runs T.filling l S → (embeddedRun l T).2.filling = S := by
  induction l with
  | nil =>
    intro T S hT hR
    cases hR with
    | nil _ _ h hr =>
      exact nil_eq h hr
  | cons x l ih =>
    intro T S hT hR
    cases hR with
    | cons _ C E _ g _ hs hr =>
      obtain ⟨c, e, hc, he⟩ := step_exists hT hs
      have hex : ∃ q : EmbeddedDisk M × EmbeddedDisk M, q.1.filling = C ∧ EmbeddedStep T g q.1 q.2 := ⟨⟨c, e⟩, hc, he⟩
      obtain ⟨h1, h2⟩ := hex.choose_spec
      have h3 := step_splits hT h2
      rw [h1] at h3
      have h4 := splits_unique hs h3
      have hrun : (embeddedRun ((g, C) :: l) T).2 = (embeddedRun l hex.choose.2).2 := by
        simp only [embeddedRun]; rw [dite_eq_left hex]
      rw [hrun]
      exact ih _ S (step_facts hT h2).1.gE (h4 ▸ hr)

/-- Every child of a drawn trace, the survivor included, is a disk with the filling which the trace names. -/
theorem child_facts {S : SegmentTrace} {T : EmbeddedDisk M} (hT : DiskGeometry T) (hR : Runs T.filling S.steps S.survivor)
    {u : ℕ} (hu : u ≤ S.steps.length) :
    DiskGeometry ((drawTrace S T).child u) ∧ ((drawTrace S T).child u).filling = S.fillingAt u := by
  obtain ⟨h1, -, h3, h4⟩ := run_facts S.steps T S.survivor S hT hR
  rcases hu.lt_or_eq with h | rfl
  · obtain ⟨g1, g2, g3⟩ := h4 u _ (List.getElem?_eq_getElem h)
    refine ⟨(step_facts g1 g3).1.gC, g2.trans ?_⟩
    simp [SegmentTrace.fillingAt, List.getElem?_eq_getElem h]
  · have e1 : (drawTrace S T).states[S.steps.length]? = none := List.getElem?_eq_none h1.le
    have e2 : (drawTrace S T).child S.steps.length = (drawTrace S T).last := by simp [DrawnTrace.child, e1]
    have e3 : (drawTrace S T).state S.steps.length = (drawTrace S T).last := by simp [DrawnTrace.state, e1]
    rw [e2]
    refine ⟨e3 ▸ h3, (last_filling S.steps T S.survivor hT hR).trans ?_⟩
    simp [SegmentTrace.fillingAt]

/-! ### Another first slot -/

theorem reroot_exists {K : EmbeddedDisk M} (hK : DiskGeometry K) {i : ℕ} {E : Disk K.filling.1}
    (h : reroot K.filling.2 i = some E) : ∃ T : EmbeddedDisk M, EmbeddedReroot K T i ∧ T.filling = ⟨K.filling.1, E⟩ := by
  unfold reroot at h
  split_ifs at h with hex
  cases h
  obtain ⟨g, -, h1⟩ := P1283.rerootLifting_of n M K.filling.1 K.filling.2 _ i K.dart K.anchor K.blue hex.choose_spec hK.injective
  exact ⟨_, h1, rfl⟩

theorem filling_unique {F G : S08.Filling} {i : ℕ} (h : ∃ A : Disk G.1, F = ⟨_, A⟩ ∧ IsReroot A G.2 i) {E : Disk F.1}
    (hE : IsReroot F.2 E i) : G = ⟨F.1, E⟩ := by
  obtain ⟨A, rfl, h⟩ := h
  exact congrArg (Sigma.mk G.1) (P503.isReroot_unique h hE)

theorem reroot_filling {K T : EmbeddedDisk M} {i : ℕ} (hT : EmbeddedReroot K T i) {E : Disk K.filling.1}
    (h : reroot K.filling.2 i = some E) : T.filling = ⟨K.filling.1, E⟩ := by
  unfold reroot at h
  split_ifs at h with hex
  cases h
  exact filling_unique (reroot_is hT) hex.choose_spec

theorem reroot_same {K T : EmbeddedDisk M} {i : ℕ} (hK : DiskGeometry K) (h : EmbeddedReroot K T i) (h0 : K.filling.1 ≠ 0) :
    T.flags = K.flags ∧ T.cell = K.cell := by
  obtain ⟨e, h1, -, -⟩ := reroot_dart h h0
  have hT := (P1284.reroot_inheritance n M K T i h hK).1
  have hf : T.flags = K.flags := by
    ext u
    rw [(good hT).flags_iff, (good hK).flags_iff]
    exact ⟨fun ⟨a, ha⟩ => ⟨e a, (h1 a).symm.trans ha⟩, fun ⟨a, ha⟩ => ⟨e.symm a, by rw [h1, e.apply_symm_apply, ha]⟩⟩
  refine ⟨hf, ?_⟩
  have hs : T.edgeSkeleton = K.edgeSkeleton := by
    unfold EmbeddedDisk.edgeSkeleton
    refine Subset.antisymm (iUnion_subset fun a => ?_) (iUnion_subset fun a => ?_)
    · rw [h1]; exact subset_iUnion (fun b => tutteSideTrace M (K.dart b)) (e a)
    · have := h1 (e.symm a)
      rw [e.apply_symm_apply] at this
      rw [← this]; exact subset_iUnion (fun b => tutteSideTrace M (T.dart b)) (e.symm a)
  have h2 : T.filling.1 ≠ 0 := h.1 ▸ h0
  unfold EmbeddedDisk.cell
  rw [hf, hs]
  simp only [h0, h2, false_and]

theorem reroot_slot {K T : EmbeddedDisk M} {i : ℕ} (h : EmbeddedReroot K T i) (h0 : K.filling.1 ≠ 0) {a b : ℤ}
    (hab : b ≡ a + i [ZMOD (K.filling.1 : ℤ)]) : slotAt T a = slotAt K b := by
  obtain ⟨e, he, hd⟩ := P1284.embedded_reroot_isReroot h h0
  have hp : (0 : ℤ) < K.filling.1 := by omega
  have h1 : (a % (T.filling.1 : ℤ)).toNat = (a % (K.filling.1 : ℤ)).toNat := by rw [h.1]
  have h1' := h.1
  have h2 := Int.emod_nonneg a hp.ne'
  have h3 := Int.emod_lt_of_pos a hp
  have h4 := Int.emod_nonneg b hp.ne'
  have h5 := he.2.2.2.2 (a % (K.filling.1 : ℤ)).toNat (by omega)
  have h6 : ((a % (K.filling.1 : ℤ)).toNat + i) % K.filling.1 = (b % (K.filling.1 : ℤ)).toNat := by
    zify
    rw [Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h4, Int.emod_add_emod]
    exact hab.symm
  rw [h6] at h5
  unfold slotAt
  rw [h1, ← h5, Option.map_map]
  congr 1
  funext c
  exact hd c

end CriticalFK.P1930
