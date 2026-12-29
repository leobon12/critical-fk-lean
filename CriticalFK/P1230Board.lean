import CriticalFK.P1230Slots
import CriticalFK.P909Data
import CriticalFK.P957Slots
import CriticalFK.P488Paths

/-! P1230: the finite board, read from split, word and slot numbers. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1230
open I01 S03 S08 S48 P490 P656 P657 P799 P909

/-- The slot (from the source) of the number `m` on the side `a`; the target has the slot `left + 1`. -/
def place (b : SideLengths) (a : F14.Side) (m : ℕ) : ℕ :=
  match a with | .left => b.left - m | .right => b.left + 2 + m

/-- The slot `p` is eligible at the start. -/
def InWin (w : Window) (p : ℕ) : Prop := ∀ q, w = some q → q.1 ≤ p ∧ p < q.2

theorem rim_place (F : SlotFrame) (a : F14.Side) {m : ℕ} (hm : m < F.lengths.get a) :
    (frameRim F)[place F.lengths a m]? = (F.sideList a)[m]? := by
  cases a
  · change m < F.left.length at hm
    change (F.active :: (F.left.reverse ++ F.target :: F.right))[F.left.length - m]? = F.left[m]?
    obtain ⟨q, hq⟩ : ∃ q, F.left.length - m = q + 1 := ⟨F.left.length - m - 1, by omega⟩
    rw [hq, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega)]
    congr 1; omega
  · change (F.active :: (F.left.reverse ++ F.target :: F.right))[F.left.length + 2 + m]? = F.right[m]?
    rw [show F.left.length + 2 + m = (F.left.length + (m + 1)) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp)]
    simp

theorem rim_target (F : SlotFrame) : (frameRim F)[F.lengths.left + 1]? = some F.target := by
  change (F.active :: (F.left.reverse ++ F.target :: F.right))[F.left.length + 1]? = _
  rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
  simp

section
variable {x : FanInput} {J : JoinedDisk x.1.1 x.1.2} {w : Window} {t : ℕ}

abbrev root (J : JoinedDisk x.1.1 x.1.2) (w : Window) := startCaller J x.2 w

/-- The frame of the root. -/
abbrev rootFrame (J : JoinedDisk x.1.1 x.1.2) (w : Window) (t : ℕ) : SlotFrame :=
  frameAt (root J w).disk.boundary (root J w).sourceIndex ((root J w).disk.boundary.idxOf t)

theorem root_valid : CallerValid (x := seeded J x.2) (root J w) := fan_valid x.1 J x.2 w [] rfl

theorem root_rim : (root J w).originalRim = (root J w).disk.boundary.rotate (root J w).sourceIndex := by
  cases w with
  | none => rfl
  | some w => exact (List.rotate_zero _).symm

theorem root_per : (root J w).disk.filling.1 = x.1.1 := by cases w <;> rfl
theorem root_pool : (root J w).poolKey = J.interior.key := by cases w <;> rfl

theorem root_length : (root J w).originalRim.length = x.1.1 := by
  rw [root_rim, List.length_rotate, boundary_length, root_per]

theorem root_nodup : (root J w).originalRim.Nodup := by
  rw [root_rim]; exact List.nodup_rotate.2 (boundary_nodup _ root_valid.1)

theorem root_frame (ht : (root J w).target (seeded J x.2) = some t) : (root J w).originalRim = frameRim (rootFrame J w t) := by
  obtain ⟨E, r, hr⟩ := P480.rer_exists (root J w).sourceIndex (root J w).disk.filling
  have h := caller_initial_root root_valid ht hr
  have h2 := h.rim (caller_initial root_valid ht)
  rw [← h2, atRoot_boundary _ hr, root_rim]

theorem root_target (ht : (root J w).target (seeded J x.2) = some t) : (rootFrame J w t).target = t := by
  have h1 : t ∈ (root J w).disk.boundary := root_valid.2.1 t (target_spec ht).1
  rw [frameAt_target _ (List.idxOf_lt_length_iff.2 h1), List.getElem?_idxOf h1]; rfl

theorem root_split (ht : (root J w).target (seeded J x.2) = some t) : callerSplit (seeded J x.2) (root J w) = (rootFrame J w t).lengths := by
  unfold callerSplit; rw [ht]; rfl

theorem counts_le (w : Window) (b : SideLengths) (s : F14.Side) : (initialCounts w b).get s ≤ b.get s := by
  cases w with
  | none => exact le_rfl
  | some p => cases s
              · change b.left + 1 - max p.1 1 ≤ b.left; omega
              · exact min_le_left _ _

/-- The slot of the entry `j`. -/
abbrev entrySlot (x : FanInput) (J : JoinedDisk x.1.1 x.1.2) (j : ℕ) : ℕ := P842.slot x.1.1 (targetSeed x.2 J.interior.key j)

theorem targetAt_eq (hk : 0 < x.1.1) (j : ℕ) :
    (root J w).targetAt (seeded J x.2) j = (root J w).originalRim[entrySlot x J j]? := by
  rw [P957.targetAt_slot (seeded J x.2) (root J w) (by rw [root_length]; exact hk), root_length, root_pool]

theorem elig_iff {p u : ℕ} (hu : (root J w).originalRim[p]? = some u) : u ∈ (root J w).eligible ↔ InWin w p := by
  cases w with
  | none =>
    refine iff_of_true ?_ (fun _ h => by cases h)
    have := List.mem_of_getElem? hu
    rw [root_rim, List.mem_rotate] at this
    exact this
  | some q =>
    obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    have h : (root J (some q)).originalRim[p] ∈ (J.interior.boundary.take q.2).drop q.1 ↔ q.1 ≤ p ∧ p < q.2 :=
      P950.slice_mem_getElem (boundary_nodup _ (root_valid (w := some q) (J := J)).1) q.1 q.2 p hp
    exact h.trans ⟨fun h r hr => by cases hr; exact h, fun h => h q rfl⟩

theorem slot_inj {p q u : ℕ} (h1 : (root J w).originalRim[p]? = some u) (h2 : (root J w).originalRim[q]? = some u) : p = q := by
  obtain ⟨a, b⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨c, d⟩ := List.getElem?_eq_some_iff.1 h2
  exact root_nodup.getElem_inj_iff.1 (b.trans d.symm)

/-- The first eligible entry is the target. -/
theorem first_slot (hk : 0 < x.1.1) (ht : (root J w).target (seeded J x.2) = some t) {j : ℕ} (h1 : ∀ i < j, ¬ InWin w (entrySlot x J i))
    (h2 : InWin w (entrySlot x J j)) (h3 : 0 < entrySlot x J j) :
    entrySlot x J j = (callerSplit (seeded J x.2) (root J w)).left + 1 := by
  have hlt : entrySlot x J j < (root J w).originalRim.length := by rw [root_length]; exact P957.slot_lt hk _
  have ha : (root J w).active = (root J w).originalRim[0]'(by omega) := by
    have h4 := (caller_initial_root root_valid ht (P480.rer_exists (root J w).sourceIndex (root J w).disk.filling).choose_spec.choose_spec)
    have h5 : (root J w).originalRim[0]? = some (root J w).active := by
      have h6 : (root J w).sourceIndex < (root J w).disk.boundary.length := by
        rw [boundary_length]
        exact root_valid.2.2.resolve_right (by rw [root_per]; omega)
      rw [root_rim, List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt h6]
      unfold FanCaller.active
      rw [List.getElem?_eq_getElem h6]; rfl
    exact (Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h5)).symm
  have hg := List.getElem?_eq_getElem hlt
  have hex : ∃ j, ∃ t, (root J w).targetAt (seeded J x.2) j = some t ∧ t ∈ (root J w).eligible ∧ t ≠ (root J w).active :=
    ⟨j, _, (targetAt_eq hk j).trans hg, (elig_iff hg).2 h2, by
      rw [ha]; exact fun h => h3.ne' (root_nodup.getElem_inj_iff.1 h)⟩
  have hf : Nat.find hex = j := by
    refine (Nat.find_eq_iff hex).2 ⟨⟨_, (targetAt_eq hk j).trans hg, (elig_iff hg).2 h2, ?_⟩, ?_⟩
    · rw [ha]; exact fun h => h3.ne' (root_nodup.getElem_inj_iff.1 h)
    · rintro i hi ⟨u, h4, h5, -⟩
      rw [targetAt_eq hk] at h4
      exact h1 i hi ((elig_iff h4).1 h5)
  have ht' := ht
  unfold FanCaller.target at ht'
  rw [dite_eq_left hex, hf, targetAt_eq hk] at ht'
  refine slot_inj ht' ?_
  rw [root_frame ht, root_split ht, rim_target, root_target ht]

/-- The conditions of the two board lemmas. -/
structure Ready (x : FanInput) (J : JoinedDisk x.1.1 x.1.2) (w : Window) (t : ℕ) : Prop where
  two : 2 ≤ x.1.1
  window : ValidWindow x.1.1 w
  chosen : joinedDisk x.1.2 = some J
  target : (root J w).target (seeded J x.2) = some t

theorem Ready.prefix (h : Ready x J w t) :
    SidePrefix (root J w).eligible (rootFrame J w t) (initialCounts w (callerSplit (seeded J x.2) (root J w))) := by
  rw [root_split h.target]
  exact P950.Gap1_of x.1 h.two x.2 w h.window J h.chosen t h.target

/-- A step which keeps the slot `u` finds it among the old slots of a side. -/
theorem keeps_side (h : Ready x J w t) {i : ℕ} {ev} (hev : (callerTrace (seeded J x.2) (root J w))[i]? = some ev) {u : ℕ}
    (hu : Keeps (seeded J x.2) (root J w) ev u) :
    ∃ a m, m < (initialCounts w (callerSplit (seeded J x.2) (root J w))).get a ∧ ((rootFrame J w t).sideList a)[m]? = some u := by
  have ht := h.target
  have e2 : callerTrace (seeded J x.2) (root J w) = peelTrace (seeded J x.2) (6 * (J.index + 1) + 1) ⟨(root J w).disk, rootFrame J w t⟩ := by
    unfold callerTrace; rw [ht]; rfl
  rw [e2] at hev
  obtain ⟨y, h1, -, h3, h4⟩ := trace_state (root J w).eligible (rootFrame J w t).sideList _ ⟨(root J w).disk, rootFrame J w t⟩ _
    (oldBoundary_of_subset root_valid.1 root_valid.2.1) h.prefix (fun _ _ _ => rfl) i ev hev
  have hle := fun s => (kept_spec ((peelTrace (seeded J x.2) (6 * (J.index + 1) + 1) ⟨(root J w).disk, rootFrame J w t⟩).map (·.step))
    (rootFrame J w t).lengths (initialCounts w (callerSplit (seeded J x.2) (root J w))) i
    (fun s => by rw [root_split ht]; exact counts_le _ _ s) s).1
  cases hs : ev.step with
  | face s runs => exact absurd hu.1 (by rw [detached_face_fresh _ _ ev s runs hs]; simp)
  | bridge s j =>
    have hb := bridgeBoundaries_of _ _ y ev h1 s j hs
    obtain ⟨h5, h6⟩ := hu
    unfold detachedCaller at h5 h6
    rw [hs] at h5 h6
    dsimp only at h5 h6
    split_ifs at h5 h6 with h7
    · exact absurd h5 (by simp [freshCaller])
    · obtain ⟨h8, h9⟩ := List.mem_filter.1 h6
      have h9 : u ∈ ev.child.boundary := by simpa using h9
      rw [hb, mem_bridgeList] at h9
      obtain ⟨m, -, h10⟩ := h9
      obtain ⟨p, q⟩ := List.getElem?_eq_some_iff.1 h10
      have h11 := ((h3 s).2 m p).1 (by rw [q]; exact h8)
      exact ⟨s, m, h11.trans_le (hle s), (h4 s m h11).symm.trans h10⟩

/-- **An entry which is no old slot of a side is free.** -/
theorem board_free (h : Ready x J w t) (j : ℕ)
    (hp : ∀ a m, m < (initialCounts w (callerSplit (seeded J x.2) (root J w))).get a →
      entrySlot x J j ≠ place (callerSplit (seeded J x.2) (root J w)) a m) :
    board w x j = (0, targetSeed x.2 J.interior.key j) := by
  have hk : 0 < x.1.1 := by have := h.two; omega
  have he : {i | ∃ i' ev t, i = i' + 1 ∧ (callerTrace (seeded J x.2) (root J w))[i']? = some ev ∧
      (root J w).targetAt (seeded J x.2) j = some t ∧ (detachedCaller (seeded J x.2) (root J w) ev).fresh = false ∧
      t ∈ (detachedCaller (seeded J x.2) (root J w) ev).eligible} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨i, ev, u, rfl, h1, h2, h3, h4⟩
    obtain ⟨a, m, h5, h6⟩ := keeps_side h h1 ⟨h3, h4⟩
    rw [targetAt_eq hk] at h2
    refine hp a m h5 (slot_inj h2 ?_)
    rw [root_frame h.target, root_split h.target, rim_place _ _ (by rw [← root_split h.target]; exact h5.trans_le (counts_le _ _ _))]
    exact h6
  unfold board
  rw [h.chosen]
  dsimp only
  rw [he, Nat.sInf_empty]
  rfl

/-- Once the rest of a side is at most `m`, it stays so. -/
theorem kept_after {W : List F14.Step} {b n : SideLengths} (hn : ∀ s, n.get s ≤ b.get s) {a : F14.Side} {p q lp m : ℕ} {dp : SideLengths}
    (hpq : p < q) (f1 : W[p]? = some (.bridge a lp)) (f2 : runLengths b (W.take p) = some dp) (f3 : dp.get a - lp ≤ m)
    (f4 : (runLengths b (W.take q)).isSome) (f5 : m < (kept b n W q).get a) : False := by
  have f6 : W.take (p + 1) = W.take p ++ [.bridge a lp] := by
    rw [List.take_add_one, f1]; rfl
  obtain ⟨e, he⟩ := P488.take_some f4 (p + 1)
  rw [List.take_take, min_eq_left (by omega)] at he
  have f7 := (kept_spec W b n q hn a).2.1 (p + 1) (by omega) e he
  rw [f6, P163.runLengths_append, f2, Option.bind_some] at he
  simp only [runLengths, Option.bind_eq_some_iff, Option.some.injEq] at he
  obtain ⟨e', he1, rfl⟩ := he
  unfold lengthStep at he1
  dsimp only at he1
  split_ifs at he1 with hle
  have f8 : e'.get a = dp.get a - lp - 2 := by
    obtain rfl := Option.some.inj he1
    cases a <;> rfl
  omega

/-- The initial counts of the root. -/
abbrev start (J : JoinedDisk x.1.1 x.1.2) (w : Window) : SideLengths := initialCounts w (callerSplit (seeded J x.2) (root J w))

end
end CriticalFK.P1230
