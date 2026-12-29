import CriticalFK.P1291Tail

/-! P1665: the tree of a caller stopped before its first step has the paths of the tree of the caller; the children
of a caller stopped later are children of the caller. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1665
open I01 S03 S08 S48 P656 P1291

variable {k : ℕ} {x : FiniteSample k}

theorem target_congr {c d : FanCaller (ST1.representative x.1.1)} (h1 : d.poolKey = c.poolKey)
    (h2 : d.originalRim = c.originalRim) (h3 : d.eligible = c.eligible) (h4 : d.active = c.active) :
    d.target x = c.target x := by
  have e : ∀ j, d.targetAt x j = c.targetAt x j := fun j => by unfold FanCaller.targetAt; rw [h1, h2]
  unfold FanCaller.target
  simp only [e, h3, h4]

theorem self_lengths {l : List ℕ} {s : ℕ} (hs : s < l.length ∨ l = []) :
    (frameAt l s s).lengths = ⟨l.length - 1, 0⟩ := by
  rcases hs with hs | rfl
  · simp [frameAt, SlotFrame.lengths, Nat.mod_eq_of_lt hs]
  · simp [frameAt, SlotFrame.lengths]

section children
variable {c : FanCaller (ST1.representative x.1.1)} {z : PeelState (ST1.representative x.1.1)}

theorem filter_twice {l : List ℕ} {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ u ∈ l, q u → p u) :
    (l.filter (fun u => decide (p u))).filter (fun u => decide (q u)) = l.filter fun u => decide (q u) := by
  rw [List.filter_filter]
  refine List.filter_congr fun u hu => ?_
  by_cases hq : q u
  · simp [hq, h u hu hq]
  · simp [hq]

/-- A step cuts off the same caller, if no old label outside of the survivor comes back. -/
theorem detached_same (e : PeelEvent (ST1.representative x.1.1))
    (h : ∀ s j, e.step = .bridge s j → ∀ u ∈ c.eligible, u ∈ e.child.boundary → u ∈ z.pointedDisk.boundary) :
    detachedCaller x (stopped c z) e = detachedCaller x c e := by
  rcases e with ⟨step, inst, C, Z⟩
  cases step with
  | face s runs => rfl
  | bridge s j =>
    have h1 : (stopped c z).eligible.filter (· ∈ C.boundary) = c.eligible.filter (· ∈ C.boundary) :=
      filter_twice fun u hu => h s j rfl u hu
    simp only [detachedCaller, h1]
    rfl

/-- The last survivor of a route which still has a step is the same. -/
theorem terminal_same (hc : CallerValid c) {l : ℕ}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) {t : ℕ}
    (hd : (stopped c z).target x = some t) (hl : l < (callerTrace x c).length)
    (h : ∀ e ∈ callerTrace x (stopped c z), ∀ u ∈ c.eligible, u ∈ e.after.disk.boundary → u ∈ z.pointedDisk.boundary) :
    terminalCaller x (stopped c z) = terminalCaller x c := by
  obtain ⟨hct, -⟩ := stopped_target hc hz hd
  obtain ⟨htr, -⟩ := stopped_trace hc hz hd
  have hlast : (callerTrace x (stopped c z)).getLast? = (callerTrace x c).getLast? := by
    rw [htr, List.getLast?_drop, ite_eq_right (by omega)]
  obtain ⟨e, he⟩ : ∃ e, (callerTrace x c).getLast? = some e := by
    rw [← Option.isSome_iff_exists, List.getLast?_isSome]
    exact List.ne_nil_of_length_pos (by omega)
  have hm : e ∈ callerTrace x (stopped c z) := List.mem_of_getLast? (hlast.trans he)
  have h1 : (stopped c z).eligible.filter (fun u => u ≠ t ∧ u ∈ e.after.disk.boundary) =
      c.eligible.filter (fun u => u ≠ t ∧ u ∈ e.after.disk.boundary) :=
    filter_twice (q := fun u => u ≠ t ∧ u ∈ e.after.disk.boundary) fun u hu hq => h e hm u hu hq.2
  unfold terminalCaller
  simp only [hd, hct, hlast, he, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.getD_some, h1]
  rfl
end children

section start
variable {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c)
include hc

/-- Rooted at the active slot the disk has the same labels, the active one first. -/
theorem start_disk (hp : 0 < c.disk.filling.1) :
    (P872.start x c).pointedDisk = c.disk.rerootAt (c.disk.boundary.idxOf c.active) ∧
      (∀ u, u ∈ (P872.start x c).pointedDisk.boundary ↔ u ∈ c.disk.boundary) ∧
      (P872.start x c).pointedDisk.boundary[0]? = some c.active ∧ c.active ∈ c.disk.boundary := by
  have hs : c.sourceIndex < c.disk.boundary.length := by
    rw [boundary_length]; exact hc.2.2.resolve_right (by omega)
  have ha : (P872.start x c).frame.active = c.active := frameAt_active _ hs
  have hm : c.active ∈ c.disk.boundary := by
    unfold FanCaller.active
    rw [List.getElem?_eq_getElem hs, Option.getD_some]
    exact List.getElem_mem hs
  have h0 : (P872.start x c).pointedDisk = c.disk.rerootAt (c.disk.boundary.idxOf c.active) := by
    unfold PeelState.pointedDisk
    rw [ha]; rfl
  obtain ⟨E, r, h1, h2, h3⟩ := rerooted_active c.disk hm
  refine ⟨h0, fun u => ?_, ?_, hm⟩
  · rw [h0, h1, atRoot_boundary _ h2, List.mem_rotate]
  · rw [h0, h1]; exact h3

theorem start_eligible : (stopped c (P872.start x c)).eligible = c.eligible := by
  refine List.filter_eq_self.2 fun u hu => decide_eq_true ?_
  have hu := hc.2.1 u hu
  refine ((start_disk hc ?_).2.1 u).2 hu
  rw [← boundary_length]; exact List.length_pos_of_mem hu

theorem start_active (hp : 0 < c.disk.filling.1) : (stopped c (P872.start x c)).active = c.active := by
  change (P872.start x c).pointedDisk.boundary[0]?.getD 0 = _
  rw [(start_disk hc hp).2.2.1, Option.getD_some]

omit hc in
theorem no_target {d : FanCaller (ST1.representative x.1.1)} (h : d.eligible = []) : d.target x = none := by
  cases ht : d.target x with
  | none => rfl
  | some t => have := (target_spec ht).1; rw [h] at this; simp at this

theorem start_target : (stopped c (P872.start x c)).target x = c.target x := by
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · have h0 : c.eligible = [] := List.eq_nil_iff_forall_not_mem.2 fun u hu => by
      have := List.length_pos_of_mem (hc.2.1 u hu)
      rw [boundary_length] at this; omega
    rw [no_target h0, no_target ((start_eligible hc).trans h0)]
  · exact target_congr rfl rfl (start_eligible hc) (start_active hc hp)

omit hc in
theorem start_before : P872.before (P872.start x c) (callerTrace x c) 0 = some (P872.start x c) := rfl

omit hc in
theorem pointed_length (z : PeelState (ST1.representative x.1.1)) (h : z.frame.active ∈ z.disk.boundary ∨ z.disk.filling.1 = 0) :
    z.pointedDisk.boundary.length = z.disk.boundary.length := by
  rcases h with h | h
  · obtain ⟨E, r, h1, h2, h3⟩ := rerooted_active z.disk h
    unfold PeelState.pointedDisk
    rw [h1, atRoot_boundary _ h2, List.length_rotate]
  · rw [boundary_length, boundary_length]
    unfold PeelState.pointedDisk EmbeddedDisk.rerootAt
    split <;> rfl

/-- **The path does not see the root.** -/
theorem start_path (P : ℝ) : callerPath x (stopped c (P872.start x c)) P = callerPath x c P := by
  rw [P661.callerPath_eq, P661.callerPath_eq]
  congr 1
  funext n
  cases ht : c.target x with
  | some t =>
    rw [stopped_sides hc (start_before) ((start_target hc).trans ht), Nat.zero_add]
  | none =>
    have ht' := (start_target hc).trans ht
    have e1 : callerTrace x c = [] := by simp [callerTrace, ht]
    have e2 : callerTrace x (stopped c (P872.start x c)) = [] := by simp [callerTrace, ht']
    have key : callerSplit x (stopped c (P872.start x c)) = callerSplit x c := by
      unfold callerSplit
      rw [ht, ht', Option.getD_none, Option.getD_none]
      change (frameAt (P872.start x c).pointedDisk.boundary 0 ((P872.start x c).pointedDisk.boundary.idxOf _)).lengths = _
      rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
      · have h1 : c.disk.boundary = [] := List.length_eq_zero_iff.1 (by rw [boundary_length, hp])
        have h2 : (P872.start x c).pointedDisk.boundary = [] :=
          List.length_eq_zero_iff.1 (by rw [pointed_length _ (.inr hp)]; exact List.length_eq_zero_iff.2 h1)
        rw [h1, h2]
        simp [frameAt, SlotFrame.lengths]
      · obtain ⟨-, -, h3, h4⟩ := start_disk hc hp
        have hs : c.sourceIndex < c.disk.boundary.length := by
          rw [boundary_length]; exact hc.2.2.resolve_right (by omega)
        have h5 : c.disk.boundary.idxOf c.active = c.sourceIndex := by
          unfold FanCaller.active
          rw [List.getElem?_eq_getElem hs, Option.getD_some]
          exact (boundary_nodup _ hc.1).idxOf_getElem _ hs
        have h6 : (P872.start x c).pointedDisk.boundary.length = c.disk.boundary.length :=
          pointed_length (P872.start x c) (.inl (by
            rw [show (P872.start x c).frame.active = c.active from frameAt_active _ hs]; exact h4))
        have h7 : (P872.start x c).pointedDisk.boundary.idxOf c.active = 0 := by
          obtain ⟨h, h'⟩ := List.getElem?_eq_some_iff.1 h3
          cases hL : (P872.start x c).pointedDisk.boundary with
          | nil => rw [hL] at h; simp at h
          | cons a L => simp only [hL, List.getElem_cons_zero] at h'; rw [h', List.idxOf_cons_self]
        rw [start_active hc hp, h7, h5, self_lengths (.inl hs), self_lengths (.inl (by omega)), h6]
    simp only [P661.callerSides, e1, e2, key]
end start

end CriticalFK.P1665
