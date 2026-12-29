import CriticalFK.P1589Entry
import CriticalFK.P1589Spot
import CriticalFK.P1232Order
import CriticalFK.P842Assembly
import CriticalFK.P952Law
import CriticalFK.P661Node

/-! P1589: the first exploration step of an entry is the step of the start caller with the window `[a, a+1)`; the root node. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1589
open I01 S03 S08 S48 P564 P1193 P656 P659

variable {n : ℕ} {D : Disk n} {J : JoinedDisk n D}

theorem slot_mem {L : List ℕ} {N : ℕ} (hN : L.length = N) {i : ℕ} (hi : i < N) {r : ℝ} (h : cyclicSlot N r = some ⟨i, hi⟩) :
    ((cyclicSlot L.length r).bind fun j => L[j.1]?) = L[i]? := by
  subst hN
  rw [h]; rfl

/-- The start caller with the window `[a, a+1)` aims at the slot `a`. -/
theorem start_target {u : Seeds} (hu : P657.DenseSeeds u) {a : ℕ} (ha : 0 < a) (hn : a < n) :
    (startCaller (D := ⟨n, D⟩) J u (some (a, a+1))).target (seeded (D := ⟨n, D⟩) J u) = J.interior.boundary[a]? := by
  have hl : J.interior.boundary.length = n := cap_length
  have hal : a < J.interior.boundary.length := by omega
  have he : (startCaller (D := ⟨n, D⟩) J u (some (a, a+1))).eligible = [J.interior.boundary[a]] := by
    change (J.interior.boundary.take (a+1)).drop a = _
    rw [List.drop_take, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons hal]
    rfl
  have hact : (startCaller (D := ⟨n, D⟩) J u (some (a, a+1))).active = J.interior.boundary[0] := by
    change J.interior.boundary[0]?.getD 0 = _
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  obtain ⟨j, hj⟩ := (hu J.interior.key n ⟨a, hn⟩).nonempty
  have hex : ∃ j, ∃ t, (startCaller (D := ⟨n, D⟩) J u (some (a, a+1))).targetAt (seeded (D := ⟨n, D⟩) J u) j = some t ∧
      t ∈ (startCaller (D := ⟨n, D⟩) J u (some (a, a+1))).eligible ∧ t ≠ (startCaller (D := ⟨n, D⟩) J u (some (a, a+1))).active := by
    refine ⟨j, J.interior.boundary[a], ?_, by rw [he]; exact List.mem_singleton.2 rfl, ?_⟩
    · exact (slot_mem hl hn hj).trans (List.getElem?_eq_getElem hal)
    · rw [hact]
      intro h
      have := cap_nodup.getElem_inj_iff.1 h
      omega
  unfold FanCaller.target
  rw [dite_eq_left hex]
  obtain ⟨t, h1, h2, -⟩ := Nat.find_spec hex
  rw [he] at h2
  rw [h1, List.getElem?_eq_getElem hal, List.mem_singleton.1 h2]

theorem trace_of {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} (hi : c.disk.boundary.Nodup) {a : ℕ}
    (ha : a < c.disk.boundary.length) (hs : c.sourceIndex = 0) (h : c.target x = c.disk.boundary[a]?) :
    callerTrace x c = routeTrace x c.disk 0 a ∧ callerSplit x c = (frameAt c.disk.boundary 0 a).lengths := by
  rw [List.getElem?_eq_getElem ha] at h
  unfold callerTrace callerSplit
  rw [h, hs]
  dsimp only [Option.getD_some]
  rw [hi.idxOf_getElem _ _]
  exact ⟨rfl, rfl⟩

/-- Trace, split and disk of the entry and of the start caller agree. -/
theorem entry_start (hJ : joinedDisk D = some J) {u : Seeds} (hu : P657.DenseSeeds u) {m : EntryMode} (hm : m.1 = false)
    (ha : 0 < aim n m) :
    callerTrace (J.sample, entryTape J u m) (entryCaller J (entryTape J u m) m) =
      routeTrace (J.sample, entryTape J u m) J.interior 0 (aim n m) ∧
    routeTrace (J.sample, entryTape J u m) J.interior 0 (aim n m) = routeTrace (J.sample, u) J.interior 0 (aim n m) ∧
    callerTrace (seeded (D := ⟨n, D⟩) J u) (startCaller (D := ⟨n, D⟩) J u (some (aim n m, aim n m + 1))) =
      routeTrace (J.sample, u) J.interior 0 (aim n m) ∧
    callerSplit (J.sample, entryTape J u m) (entryCaller J (entryTape J u m) m) = ⟨aim n m - 1, n - aim n m - 1⟩ ∧
    callerSplit (seeded (D := ⟨n, D⟩) J u) (startCaller (D := ⟨n, D⟩) J u (some (aim n m, aim n m + 1))) = ⟨aim n m - 1, n - aim n m - 1⟩ := by
  have hlt := aim_lt ha
  have hl : J.interior.boundary.length = n := cap_length
  have hal : aim n m < J.interior.boundary.length := by omega
  have hF : (frameAt J.interior.boundary 0 (aim n m)).lengths = ⟨aim n m - 1, n - aim n m - 1⟩ := by
    have := frame_lengths ha hal
    rwa [show J.interior.boundary.length - aim n m - 1 = n - aim n m - 1 by omega] at this
  have he := entry_eq J (entryTape J u m) hm
  have h1 := trace_of (x := (J.sample, entryTape J u m)) (c := entryCaller J (entryTape J u m) m) (a := aim n m)
    (by rw [he]; exact cap_nodup) (by rw [he]; exact hal) (by rw [he]) (by rw [entry_target J u _ hm ha, he])
  have hd : (entryCaller J (entryTape J u m) m).disk = J.interior := by rw [he]
  rw [hd] at h1
  have h2 := trace_of (x := seeded (D := ⟨n, D⟩) J u) (c := startCaller (D := ⟨n, D⟩) J u (some (aim n m, aim n m + 1))) (a := aim n m)
    cap_nodup hal rfl (start_target hu ha hlt)
  refine ⟨h1.1, ?_, h2.1, h1.2.trans hF, h2.2.trans hF⟩
  refine P952.trace_agree (y := J.sample) _ _ fun d t hd => ?_
  have h3 := P1291.cap_off hJ hd
  unfold entryTape
  rw [ite_eq_right (fun h => h3 (by simpa using h)), ite_eq_right (by simp)]

theorem rim_idx (s : ℕ) (hs : s ≤ n) : ∃ t, (rim J)[s]? = some t ∧ J.interior.boundary.idxOf t = s := by
  rcases hs.lt_or_eq with h | rfl
  · have h' : s < J.interior.boundary.length := by rw [cap_length]; exact h
    exact ⟨_, (rim_inside h).trans (List.getElem?_eq_getElem h'), cap_nodup.idxOf_getElem _ _⟩
  · refine ⟨_, rim_outside, ?_⟩
    rw [List.idxOf_eq_length (outside_off J.interior).not_mem, cap_length]

section node
variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {f : ℕ → ℕ}
  (hL : ∀ j, ∃ t, c.targetAt x j = some t ∧ c.disk.boundary.idxOf t = f j)
include hL

theorem node_labels (hf : c.disk.filling.1 = n) : (fun j => match c.targetAt x j with
      | none => (.inl () : Unit ⊕ ℝ)
      | some slot => .inr ((c.disk.boundary.idxOf slot : ℝ) / c.disk.filling.1)) = fun j => .inr ((f j : ℝ) / n) := by
  funext j
  obtain ⟨t, h1, h2⟩ := hL j
  rw [h1, hf, ← h2]

theorem node_order : (fun j : ℕ => match c.targetAt x j.unpair.1, c.targetAt x j.unpair.2 with
      | some s, some t => (.inr (if c.disk.boundary.idxOf s ≤ c.disk.boundary.idxOf t then 0 else 1) : Unit ⊕ ℕ)
      | _, _ => .inl ()) = fun j : ℕ => .inr (if f j.unpair.1 ≤ f j.unpair.2 then 0 else 1) := by
  funext j
  obtain ⟨t, h1, h2⟩ := hL j.unpair.1
  obtain ⟨s, h3, h4⟩ := hL j.unpair.2
  rw [h1, h3, ← h2, ← h4]
end node

theorem node_path {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (P : ℝ) : callerPath x c P =
    P661.sidesPath P fun i => (S08.runLengths (callerSplit x c) ((callerSteps x c).take i)).getD (callerSplit x c) := by
  rw [P661.callerPath_eq]
  congr 1
  funext i
  rw [P661.callerSides_run]; rfl

/-- **The root node.** -/
theorem entry_node {v : Seeds} (u : Seeds) {m : EntryMode} (hm : m.1 = false) (P : ℝ) :
    callerNode (J.sample, entryTape J u m) (entryCaller J v m) (Encodable.encode ([] : List ℕ)) P (pairAreaUnit P) =
      rootNode P n m (callerSplit (J.sample, entryTape J u m) (entryCaller J v m),
        callerSteps (J.sample, entryTape J u m) (entryCaller J v m)) (diskVolume D) := by
  have he := entry_eq J v hm
  have hL : ∀ j, ∃ t, (entryCaller J v m).targetAt (J.sample, entryTape J u m) j = some t ∧
      (entryCaller J v m).disk.boundary.idxOf t = slotOf n (m.2.2.1 j) := fun j => by
    rw [entry_targetAt J u v hm, show (entryCaller J v m).disk = J.interior by rw [he]]
    exact rim_idx _ (slotOf_le _)
  have hp : (entryCaller J v m).positive = false := by rw [he]
  have hfr : (entryCaller J v m).fresh = false := by rw [he]
  have hf : (entryCaller J v m).disk.filling.1 = n := by rw [he]; rfl
  have hv : diskVolume (entryCaller J v m).disk.filling.2 = diskVolume D := by rw [he]; rfl
  have hl : (callerTrace (J.sample, entryTape J u m) (entryCaller J v m)).length =
    (callerSteps (J.sample, entryTape J u m) (entryCaller J v m)).length := by simp [callerSteps]
  generalize entryCaller J v m = c at *
  unfold callerNode rootNode callerDirection
  exact congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk hp (congrArg₂ Prod.mk (by rw [hp]; rfl)
    (congrArg₂ Prod.mk (ite_eq_right (by simp [hfr])) (congrArg₂ Prod.mk (by rw [hl]) (congrArg₂ Prod.mk (by rw [hv])
      (congrArg₂ Prod.mk (node_path _ _ _) (congrArg₂ Prod.mk (node_labels hL hf) (node_order hL))))))))

/-- The child of rank `i`, also if it is the first piece. -/
theorem child_at {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} (ht : (c.target x).isSome) {i : ℕ}
    (hi : i < (callerTrace x c).length)
    (hr : P910.rest (callerSplit x c) (callerSteps x c) < P909.sizeAt (callerSplit x c, callerSteps x c)
      (P909.pick (callerSplit x c, callerSteps x c) i)) :
    ∃ ev, (callerTrace x c)[P909.pick (callerSplit x c, callerSteps x c) i]? = some ev ∧
      ev.child.filling.1 = P909.sizeAt (callerSplit x c, callerSteps x c) (P909.pick (callerSplit x c, callerSteps x c) i) ∧
      (callerChildren x c)[i]? = some (detachedCaller x c ev) := by
  have hl : (P910.cut x c).length = (callerTrace x c).length := by simp [P910.cut]
  have hne : callerTrace x c ≠ [] := by intro h; rw [h] at hi; simp at hi
  have hil : i < (((callerTrace x c).map (detachedCaller x c)).mergeSort (P910.down P910.per)).length := by
    rw [List.length_mergeSort, List.length_map]; exact hi
  obtain ⟨d, h1⟩ : ∃ d, (((callerTrace x c).map (detachedCaller x c)).mergeSort (P910.down P910.per))[i]? = some d :=
    ⟨_, List.getElem?_eq_getElem hil⟩
  have h2 := P910.sort_sel P910.per _ h1
  rw [P910.detached_cut, ← P1232.pick_cut c ht, List.getElem?_map, Option.map_eq_some_iff] at h2
  obtain ⟨ev, he, hd⟩ := h2
  have hs : ev.child.filling.1 = P909.sizeAt (callerSplit x c, callerSteps x c) (P909.pick (callerSplit x c, callerSteps x c) i) := by
    rw [P1232.size_cut c ht]
    simp only [List.getD_eq_getElem?_getD, P910.cut, List.getElem?_map, he, Option.map_some, Option.getD_some]
  refine ⟨ev, he, hs, ?_⟩
  rw [P910.children_eq, hd]
  refine P1232.sort_append_mpr P910.per _ (terminalCaller x c) (fun e h => (P910.terminal_perimeter h hne).ge) ?_ h1
  rw [← hd, P910.per, P910.detached_disk, hs]
  exact hr

end CriticalFK.P1589
