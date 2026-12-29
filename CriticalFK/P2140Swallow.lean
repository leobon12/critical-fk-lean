import CriticalFK.P2140Walk

/-! P2140: a slot u on one side of a route stands at a fixed height above the target as long as this side is longer. If a step makes the side shorter
than this height, then the step is a bridge, and u goes to the child which it cuts off. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2140
open I01 S03 S08 S48 P656 P659 P2046 P1291

variable {k : ℕ} {x : FiniteSample k}

theorem fork_exists {f : SlotFrame} {s : Side} {h u : ℕ} (hu : (f.sideList s)[h]? = some u) : ∃ g, Fork s h f g ∧ g.target = u := by
  cases s
  · exact ⟨⟨u, f.active, f.left.drop (h + 1), (f.left.take h).reverse ++ f.target :: f.right⟩, ⟨rfl, hu, rfl, rfl⟩, rfl⟩
  · exact ⟨⟨u, f.active, (f.right.take h).reverse ++ f.target :: f.left, f.right.drop (h + 1)⟩, ⟨rfl, hu, rfl, rfl⟩, rfl⟩

theorem keep_height {z : PeelState (ST1.representative x.1.1)} {a} (ha : IsPeelEvent x z a) {s : Side} {h u : ℕ}
    (hu : (z.frame.sideList s)[h]? = some u) (hh : h < (a.after.frame.sideList s).length) : (a.after.frame.sideList s)[h]? = some u := by
  obtain ⟨g, H, rfl⟩ := fork_exists hu
  obtain ⟨g', h1, H'⟩ := fork_event H ha hh
  have h2 : g'.target = g.target := P656.applySlot_target h1.2.2.1
  rw [← h2]; exact H'.target

variable {c : FanCaller (ST1.representative x.1.1)} {t : ℕ}

/-- The place at the start. -/
theorem height_start (hc : Ready x c t) {u : ℕ} (hu : u ∈ c.disk.boundary) (h0 : 0 < c.disk.boundary.idxOf u) (hne : c.disk.boundary.idxOf u ≠ c.disk.boundary.idxOf t) :
    ((frameAt c.disk.boundary 0 (c.disk.boundary.idxOf t)).sideList (sideOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf u)))[
      heightOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf u)]? = some u := by
  have hl := List.idxOf_lt_length_iff.2 hu
  have F := frame_fork hc.index_pos (List.idxOf_lt_length_iff.2 hc.mem) h0 hl hne
  rw [F.target]
  have hp : 0 < c.disk.boundary.length := by omega
  simp only [frameAt]
  rw [Nat.mod_eq_of_lt hl, List.getElem?_rotate hp, Nat.zero_add, Nat.mod_eq_of_lt hl, List.getElem?_idxOf hu]
  rfl

theorem height_at (hc : Ready x c t) {s : Side} {h u : ℕ} (hu : ((frameAt c.disk.boundary 0 (c.disk.boundary.idxOf t)).sideList s)[h]? = some u) :
    ∀ n, (∀ m ≤ n, h < (P661.callerSides x c m).get s) → ∀ z, stateAt x c n = some z → (z.frame.sideList s)[h]? = some u := by
  intro n
  induction n with
  | zero =>
    intro _ z hz
    unfold stateAt at hz
    rw [ite_eq_left rfl, hc.target, hc.source] at hz
    cases hz; exact hu
  | succ n ih =>
    intro hh z hz
    unfold stateAt at hz
    rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel] at hz
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨y, hy, -⟩ := P2141.state_before ha
    refine keep_height (P2139.event_at ⟨hc.valid, hc.located⟩ ha hy) (ih (fun m hm => hh m (by omega)) y hy) ?_
    have := hh (n + 1) le_rfl
    rwa [sides_succ c ha, lengths_side] at this

/-- **What a step passes** goes to the child; the target does not. -/
theorem swallowed (hc : Ready x c t) {n : ℕ} {a} (ha : (callerTrace x c)[n]? = some a) {s : Side} {h u : ℕ}
    (hu : ((frameAt c.disk.boundary 0 (c.disk.boundary.idxOf t)).sideList s)[h]? = some u)
    (hh : ∀ m ≤ n, h < (P661.callerSides x c m).get s) (hs : (P661.callerSides x c (n + 1)).get s + 2 ≤ h) :
    (∃ j, a.step = .bridge s j) ∧ u ∈ a.child.boundary := by
  obtain ⟨y, hy, -⟩ := P2141.state_before ha
  have hev := P2139.event_at ⟨hc.valid, hc.located⟩ ha hy
  have h1 := height_at hc hu n hh y hy
  have hlt := (List.getElem?_eq_some_iff.1 h1).1
  rw [sides_succ c ha] at hs
  have h2 := hev.2.2.2.1
  rw [← lengths_side] at hlt
  cases hst : a.step with
  | face s' runs =>
    exfalso
    rw [hst] at h2
    simp only [S08.lengthStep] at h2
    split_ifs at h2 with h3
    rw [← Option.some.inj h2] at hs
    rcases side_cases s s' with rfl | rfl
    · rw [(get_other _ _ _).1] at hs; omega
    · rw [(get_other _ _ _).2.2.1] at hs; omega
  | bridge s' j =>
    rw [hst] at h2
    simp only [S08.lengthStep] at h2
    split_ifs at h2 with h3
    rw [← Option.some.inj h2] at hs
    rcases side_cases s s' with rfl | rfl
    · rw [(get_other _ _ _).1] at hs
      refine ⟨⟨j, rfl⟩, ?_⟩
      rw [P799.bridgeBoundaries_of _ x y a hev s' j hst]
      have h4 : u ∈ (y.frame.sideList s').drop ((y.frame.sideList s').length - j) := by
        rw [lengths_side] at hs h3
        refine List.mem_of_getElem? (i := h - ((y.frame.sideList s').length - j)) ?_
        rw [List.getElem?_drop, ← h1]; congr 1; omega
      unfold P799.bridgeList
      cases s'
      · exact List.mem_reverse.2 h4
      · exact h4
    · rw [(get_other _ _ _).2.2.1] at hs; omega

theorem target_at (hc : Ready x c t) : ∀ n z, stateAt x c n = some z → z.frame.target = t := by
  intro n
  induction n with
  | zero =>
    intro z hz
    unfold stateAt at hz
    rw [ite_eq_left rfl, hc.target, hc.source] at hz
    cases hz
    have hl := List.idxOf_lt_length_iff.2 hc.mem
    simp only [frameAt]
    rw [Nat.mod_eq_of_lt hl, List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt hl, List.getElem?_idxOf hc.mem]
    rfl
  | succ n ih =>
    intro z hz
    unfold stateAt at hz
    rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel] at hz
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨y, hy, -⟩ := P2141.state_before ha
    exact (P656.applySlot_target (P2139.event_at ⟨hc.valid, hc.located⟩ ha hy).2.2.1).trans (ih y hy)

theorem target_out (hc : Ready x c t) {n : ℕ} {a} (ha : (callerTrace x c)[n]? = some a) {s : Side} {j : ℕ} (hst : a.step = .bridge s j) :
    t ∉ a.child.boundary := by
  obtain ⟨y, hy, -⟩ := P2141.state_before ha
  have hev := P2139.event_at ⟨hc.valid, hc.located⟩ ha hy
  have ht := target_at hc n y hy
  rw [P799.bridgeBoundaries_of _ x y a hev s j hst]
  intro h
  refine (side_nodup hev.1.2.1 s).2.2.1 (ht ▸ ?_)
  unfold P799.bridgeList at h
  cases s
  · exact List.mem_of_mem_drop (List.mem_reverse.1 h)
  · exact List.mem_of_mem_drop h

end CriticalFK.P2140
