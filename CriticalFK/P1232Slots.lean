import CriticalFK.P951
import CriticalFK.P799Boundary
import CriticalFK.P656Callers
import CriticalFK.P656Initial
import CriticalFK.P656Frame

/-! P1232: an old boundary slot keeps its height until it is cut off; so the place of a slot on a detached bridge disk gives its place on the
old rim. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1232
open I01 S03 S08 S48 P656 P799

variable {k : ℕ} {x : FiniteSample k}

theorem clamp_clamp (n b c : SideLengths) : clamp (clamp n b) c = clamp n (clamp b c) := by
  simp [clamp, min_assoc]

theorem clamp_self {E : List ℕ} {b : SlotFrame} {n : SideLengths} (h : SidePrefix E b n) : clamp n b.lengths = n := by
  have h1 : n.left ≤ b.left.length := (h .left).1
  have h2 : n.right ≤ b.right.length := (h .right).1
  simp [clamp, SlotFrame.lengths, h1, h2]

/-- Eligible prefixes at the state before the event `m`; the bound `M` does not depend on the prefix. -/
theorem trace_prefixes (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)) (m : ℕ) (ev) (h : (peelTrace x fuel z)[m]? = some ev) :
    ∃ z', IsPeelEvent x z' ev ∧ runLengths z.frame.lengths (((peelTrace x fuel z).map (·.step)).take m) = some z'.frame.lengths ∧
      ∃ M : SideLengths, ∀ E n, OldBoundary E z.disk → SidePrefix E z.frame n → SidePrefix E z'.frame (clamp n M) := by
  induction fuel generalizing z m with
  | zero => simp [peelTrace] at h
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at h
    | some a =>
      have ha := nextPeel_some hn
      have ht : peelTrace x (fuel + 1) z = a :: peelTrace x fuel a.after := by simp only [peelTrace, hn]
      rw [ht] at h ⊢
      cases m with
      | zero =>
        obtain rfl : a = ev := by simpa using h
        exact ⟨z, ha, rfl, z.frame.lengths, fun E n _ h => by rwa [clamp_self h]⟩
      | succ m =>
        obtain ⟨z', h1, h2, M, h3⟩ := ih a.after m (by simpa using h)
        refine ⟨z', h1, ?_, clamp a.after.frame.lengths M, fun E n ho hE => ?_⟩
        · simp only [List.map_cons, List.take_succ_cons, runLengths, ha.2.2.2.1, Option.bind_some]
          exact h2
        · rw [← clamp_clamp]
          exact h3 E _ (oldBoundary_after ha ho) (P951.Gap2_of k x z a ha E n ho hE)

theorem slots_mem {z : PeelState (ST1.representative x.1.1)} (hz : z.Valid) {t : ℕ} (h : t ∈ z.frame.slots) : t ∈ z.disk.boundary := by
  obtain ⟨_, _, i, hi⟩ := hz
  rw [← List.mem_reverse, hi, List.mem_rotate] at h
  exact h

theorem side_slots (b : SlotFrame) (s : F14.Side) {t : ℕ} (h : t ∈ b.sideList s) : t ∈ b.slots := by
  cases s <;> simp_all [SlotFrame.sideList, SlotFrame.slots]

/-- **Heights are kept.** -/
theorem old_index {z z' : PeelState (ST1.representative x.1.1)} (hz : z.Valid) {M : SideLengths}
    (hM : ∀ E n, OldBoundary E z.disk → SidePrefix E z.frame n → SidePrefix E z'.frame (clamp n M))
    {s : F14.Side} {h t : ℕ} (ht : (z'.frame.sideList s)[h]? = some t) (hm : t ∈ z.disk.boundary) :
    (z.frame.sideList s)[h]? = some t := by
  have hms : t ∈ z.frame.slots := by
    obtain ⟨_, _, i, hi⟩ := hz
    rw [← List.mem_reverse, hi, List.mem_rotate]; exact hm
  obtain ⟨hh, he⟩ := List.getElem?_eq_some_iff.1 ht
  have hnd : z.frame.slots.Nodup := hz.2.1
  have hnd' := hnd
  simp only [SlotFrame.slots, List.nodup_cons, List.nodup_append, List.nodup_reverse, List.mem_append, List.mem_singleton,
    List.mem_reverse, List.nodup_singleton, not_or] at hnd'
  -- a slot which is on no side
  have hno (h1 : ∀ s, t ∉ z.frame.sideList s) : False := by
    have h2 : SidePrefix [t] z.frame ⟨0, 0⟩ := fun s => by
      have : (⟨0, 0⟩ : SideLengths).get s = 0 := by cases s <;> rfl
      rw [this]
      refine ⟨Nat.zero_le _, fun i hi => iff_of_false (fun h => h1 s ?_) (by omega)⟩
      rw [List.mem_singleton] at h
      exact h ▸ List.getElem_mem hi
    have h3 := (hM [t] _ (oldBoundary_of_subset hz.1 (by simpa using hm)) h2 s).2 h hh
    rw [he] at h3
    have h4 := h3.1 (List.mem_singleton_self t)
    cases s <;> simp [clamp, SideLengths.get] at h4
  have hside : ∃ s0, t ∈ z.frame.sideList s0 := by
    by_contra hn
    exact hno (not_exists.1 hn)
  obtain ⟨s0, hs0⟩ := hside
  obtain ⟨h0, hl0, he0⟩ := List.getElem_of_mem hs0
  have hns (s) : (z.frame.sideList s).Nodup := by cases s <;> simp only [SlotFrame.sideList] <;> tauto
  have hdis : ∀ s s', s ≠ s' → ∀ v ∈ z.frame.sideList s, v ∉ z.frame.sideList s' := by
    have : ∀ v ∈ z.frame.left, v ∉ z.frame.right := fun v h1 h2 => by
      have := List.nodup_append.1 (List.nodup_cons.1 hnd).2
      exact this.2.2 v (by simp [h1]) v (by simpa using h2) rfl
    intro s s' hne v h1 h2
    cases s <;> cases s' <;> simp only [SlotFrame.sideList, ne_eq, not_true, reduceCtorEq, not_false_eq_true] at hne h1 h2
    · exact this v h1 h2
    · exact this v h2 h1
  have take_prefix (m : ℕ) (hm' : m ≤ (z.frame.sideList s0).length) :
      SidePrefix ((z.frame.sideList s0).take m) z.frame ((⟨0, 0⟩ : SideLengths).set s0 m) := fun s => by
    by_cases hs : s = s0
    · subst hs
      have : ((⟨0, 0⟩ : SideLengths).set s m).get s = m := by cases s <;> rfl
      rw [this]
      refine ⟨hm', fun i hi => ⟨fun h => ?_, fun h => ?_⟩⟩
      · obtain ⟨i', hi', h'⟩ := List.getElem_of_mem h
        rw [List.getElem_take] at h'
        have := (hns s).getElem_inj_iff.1 h'
        rw [List.length_take] at hi'; omega
      · exact List.mem_iff_getElem.2 ⟨i, by rw [List.length_take]; omega, List.getElem_take⟩
    · have : ((⟨0, 0⟩ : SideLengths).set s0 m).get s = 0 := by cases s <;> cases s0 <;> simp_all [SideLengths.set, SideLengths.get]
      rw [this]
      exact ⟨Nat.zero_le _, fun i hi => iff_of_false (fun h => hdis s s0 hs _ (List.getElem_mem hi) (List.mem_of_mem_take h)) (by omega)⟩
  have use (m : ℕ) (hm' : m ≤ (z.frame.sideList s0).length) := (hM _ _ (oldBoundary_of_subset hz.1 fun v hv =>
    slots_mem hz (side_slots _ s0 (List.mem_of_mem_take hv))) (take_prefix m hm') s).2 h hh
  have u1 := use (h0 + 1) hl0
  have u0 := use h0 hl0.le
  rw [he] at u1 u0
  have m1 : t ∈ (z.frame.sideList s0).take (h0 + 1) :=
    List.mem_iff_getElem.2 ⟨h0, by rw [List.length_take]; omega, by rw [List.getElem_take]; exact he0⟩
  have m0 : t ∉ (z.frame.sideList s0).take h0 := fun h => by
    obtain ⟨i', hi', h'⟩ := List.getElem_of_mem h
    rw [List.getElem_take, ← he0] at h'
    have := (hns s0).getElem_inj_iff.1 h'
    rw [List.length_take] at hi'; omega
  replace u1 := u1.1 m1
  replace u0 := mt u0.2 m0
  have hcl (n : SideLengths) : (clamp n M).get s = min (n.get s) (M.get s) := by cases s <;> rfl
  rw [hcl] at u1 u0
  by_cases hs : s = s0
  · subst hs
    have hg (m) : ((⟨0, 0⟩ : SideLengths).set s m).get s = m := by cases s <;> rfl
    rw [hg] at u1 u0
    obtain rfl : h = h0 := by omega
    rw [List.getElem?_eq_getElem hl0, he0]
  · have : ((⟨0, 0⟩ : SideLengths).set s0 (h0 + 1)).get s = 0 := by cases s <;> cases s0 <;> simp_all [SideLengths.set, SideLengths.get]
    rw [this] at u1; omega

/-- Places on the rim, counted from the active slot. -/
theorem rim_left (b : SlotFrame) {h t : ℕ} (ht : b.left[h]? = some t) : (frameRim b)[b.left.length - h]? = some t := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 ht
  obtain ⟨m, hm⟩ : ∃ m, b.left.length - h = m + 1 := ⟨b.left.length - h - 1, by omega⟩
  rw [hm]
  unfold frameRim
  rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [List.length_reverse]; omega), List.getElem?_reverse (by omega), ← ht]
  congr 1; omega

theorem rim_right (b : SlotFrame) {h t : ℕ} (ht : b.right[h]? = some t) : (frameRim b)[b.left.length + 2 + h]? = some t := by
  unfold frameRim
  rw [show b.left.length + 2 + h = (b.left.length + 1 + h) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [List.length_reverse]; omega), List.length_reverse,
    show b.left.length + 1 + h - b.left.length = h + 1 by omega, List.getElem?_cons_succ, ht]

theorem rim_eq {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {t : ℕ} (ht : c.target x = some t) :
    c.disk.boundary.rotate c.sourceIndex = frameRim (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)) := by
  have hp := target_perimeter hc (by simp [ht])
  have hs : c.sourceIndex < c.disk.boundary.length := by
    rw [boundary_length]; exact hc.2.2.resolve_right (by omega)
  obtain ⟨i, hi⟩ := valid_frameRim (caller_initial hc ht)
  rw [← hi]
  refine rotate_eq_of_first (boundary_nodup _ hc.1) (by omega) ?_
  rw [hi]
  have h1 : (frameRim (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)))[0]? =
      some (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)).active := rfl
  change _ = (frameRim (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)))[0]?
  rw [h1, frameAt_active _ hs, List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt hs, List.getElem?_eq_getElem hs]
  rfl

/-- **Place of an old slot on a detached bridge disk.** -/
theorem bridge_place {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {m : ℕ} {ev}
    (hev : (callerTrace x c)[m]? = some ev) {s : F14.Side} {j : ℕ} (hs : ev.step = .bridge s j) :
    ∃ b, runLengths (callerSplit x c) ((callerSteps x c).take m) = some b ∧ ∀ t ∈ c.disk.boundary, t ∈ ev.child.boundary →
      match s with
      | .left => (c.disk.boundary.rotate c.sourceIndex).idxOf t + b.left = (callerSplit x c).left + 1 + ev.child.boundary.idxOf t
      | .right => (c.disk.boundary.rotate c.sourceIndex).idxOf t + j = (callerSplit x c).left + 2 + b.right + ev.child.boundary.idxOf t := by
  cases ht : c.target x with
  | none => simp [callerTrace, ht] at hev
  | some t0 =>
    have hv := caller_initial hc ht
    set f := frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t0) with hf
    have hrim := rim_eq hc ht
    rw [← hf] at hrim
    have hsp : callerSplit x c = f.lengths := by unfold callerSplit; rw [ht]; rfl
    have htr : callerTrace x c = peelTrace x (6 * (k + 1) + 1) ⟨c.disk, f⟩ := by simp only [callerTrace, ht, routeTrace]; rfl
    rw [htr] at hev
    obtain ⟨z', h1, h2, M, h3⟩ := trace_prefixes _ _ m ev hev
    refine ⟨z'.frame.lengths, ?_, ?_⟩
    · rw [hsp]; unfold callerSteps; rw [htr]; exact h2
    intro t htb htc
    have hnd : (c.disk.boundary.rotate c.sourceIndex).Nodup := List.nodup_rotate.2 (boundary_nodup _ hc.1)
    have hidx : ∀ r, (frameRim f)[r]? = some t → (c.disk.boundary.rotate c.sourceIndex).idxOf t = r := fun r hr => by
      rw [← hrim] at hr
      obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hr
      rw [← he]; exact hnd.idxOf_getElem _ _
    have hb := bridgeBoundaries_of k x z' ev h1 s j hs
    have hq := List.getElem?_idxOf htc
    set q := ev.child.boundary.idxOf t with hqd
    rw [hb] at hq
    have hj : j + 2 ≤ z'.frame.lengths.get s := by
      have := h1.2.2.2.1
      rw [hs] at this
      simp only [lengthStep] at this
      split_ifs at this with h; exact h
    have hq' := (List.getElem?_eq_some_iff.1 hq).1
    cases s with
    | left =>
      have hj' : j + 2 ≤ z'.frame.left.length := hj
      simp only [bridgeList, SlotFrame.sideList, List.length_reverse, List.length_drop] at hq hq'
      rw [List.getElem?_reverse (by rw [List.length_drop]; omega), List.getElem?_drop, List.length_drop] at hq
      have h4 := old_index (s := .left) hv h3 hq htb
      have h5 := hidx _ (rim_left f h4)
      have h6 := (List.getElem?_eq_some_iff.1 h4).1
      have h6' : z'.frame.left.length - j + (z'.frame.left.length - (z'.frame.left.length - j) - 1 - q) < f.left.length := h6
      rw [hsp, h5]
      change f.left.length - _ + z'.frame.left.length = f.left.length + 1 + q
      omega
    | right =>
      have hj' : j + 2 ≤ z'.frame.right.length := hj
      simp only [bridgeList, SlotFrame.sideList, List.length_drop] at hq hq'
      rw [List.getElem?_drop] at hq
      have h4 := old_index (s := .right) hv h3 hq htb
      have h5 := hidx _ (rim_right f h4)
      rw [hsp, h5]
      change f.left.length + 2 + _ + j = f.left.length + 2 + z'.frame.right.length + q
      omega

end CriticalFK.P1232
#print axioms CriticalFK.P1232.bridge_place
