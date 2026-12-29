import CriticalFK.P1589Root
import CriticalFK.P1589Copy

/-! P1589: a detached disk of an entry is an entry with the mode `P1193.childMode`, in its own cap. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1589
open I01 S03 S08 S48 P564 P1193 P656 P659

variable {n : ℕ} {D : Disk n} {J : JoinedDisk n D}

/-- What the copied keys read is not changed by the entry data, on both sides. -/
theorem tapes_agree (hJ : joinedDisk D = some J) {C : EmbeddedDisk (ST1.representative J.sample.1)} (hC : Below C J.interior)
    (A : SideData C) (hA : joinedDisk C.filling.2 = some A.cap) {u u' : Seeds} (m m' : EntryMode)
    (hu : ∀ q r, localKeys A.loopsMap A.births q = some r → u' q = u r) :
    ∀ q r, localKeys A.loopsMap A.births q = some r → entryTape A.cap u' m' q = entryTape J u m r := by
  intro q r h
  have h0 := hu q r h
  rcases localKeys_cases h with ⟨i, j, rfl, rfl, hi⟩ | ⟨c, a, b, j, hc, rfl, rfl, hb⟩
  · obtain ⟨d, t, s, h1, h2, h3, h4⟩ := translatedLoop_some hi
    obtain ⟨d', h5⟩ := hC d
    have h6 := P1291.cap_off hA h1
    have h7 := P1291.cap_off hJ (h5.symm.trans h3)
    unfold entryTape
    rw [ite_eq_right (fun h => h6 (h2.trans (by simpa using h))), ite_eq_right (by simp),
      ite_eq_right (fun h => h7 (h4.trans (by simpa using h))), ite_eq_right (by simp)]
    exact h0
  · obtain ⟨e, l, rfl, -, -, -, -, rfl⟩ := birthMap_some hb
    have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> decide
    unfold entryTape
    rw [ite_eq_right (fun h => hc0 (congrArg Prod.fst h)), ite_eq_right (by simp),
      ite_eq_right (fun h => hc0 (congrArg Prod.fst h)), ite_eq_right (by simp)]
    exact h0

theorem spot_out {a : ℕ} (ha : 0 < a) (hn : a < n) : P1193.spot ⟨a - 1, n - a - 1⟩ n = none := by
  rw [spot_eq, ite_eq_right (by omega), ite_eq_right (by omega)]

variable {v : Seeds} {a i : ℕ} {ev : PeelEvent (ST1.representative J.sample.1)}

/-- One label of the entry in a detached disk. -/
theorem label_child (ha : 0 < a) (hn : a < n) (hev : (routeTrace (J.sample, v) J.interior 0 a)[i]? = some ev) {A : F14.Side} {j : ℕ}
    (hst : ev.step = .bridge A j) {s : ℕ} (hs : s ≤ n) :
    let q : P1193.Word := (⟨a - 1, n - a - 1⟩, (routeTrace (J.sample, v) J.interior 0 a).map (·.step))
    ∃ t, (rim J)[s]? = some t ∧
      (∀ s', childSpot q i s = some s' → s' < ev.child.filling.1 ∧ ev.child.boundary[s']? = some t ∧ t ∈ J.interior.boundary) ∧
      (childSpot q i s = none → Off ev.child t) := by
  intro q
  have hl : J.interior.boundary.length = n := cap_length
  rcases hs.lt_or_eq with h | rfl
  · have h' : s < J.interior.boundary.length := by omega
    obtain ⟨h1, h2⟩ := spot_child (x := (J.sample, v)) (D := J.interior) cap_injective ha (by omega) hev hst h'
    rw [show J.interior.boundary.length - a - 1 = n - a - 1 by omega] at h1 h2
    refine ⟨J.interior.boundary[s], (rim_inside h).trans (List.getElem?_eq_getElem h'), fun s' hs' => ?_, fun hs' => ?_⟩
    · obtain ⟨h3, h4⟩ := h1 s' hs'
      exact ⟨h3, h4.trans (List.getElem?_eq_getElem h'), List.getElem_mem h'⟩
    · exact off_of_not_mem (x := (J.sample, v)) (trace_old _ _ (z := ⟨J.interior, _⟩)
        (P799.oldBoundary_of_subset cap_injective fun _ h => h) (List.mem_of_getElem? hev)) (List.getElem_mem h') (h2 hs')
  · refine ⟨_, rim_outside, fun s' hs' => ?_, fun _ => outside_off _⟩
    unfold childSpot at hs'
    rw [show P1193.spot q.1 s = none from spot_out ha hn] at hs'
    cases hs'

theorem slot_in {k s : ℕ} (h : s < k) : slotOf k (.inr ((s : ℝ) / k)) = s := by
  change min ⌊(s : ℝ) / k * k⌋₊ k = s
  rw [floor_label (by omega)]
  exact min_eq_left h.le

theorem slot_one (k : ℕ) : slotOf k (.inr 1) = k := by
  change min ⌊(1 : ℝ) * k⌋₊ k = k
  rw [one_mul, Nat.floor_natCast, min_self]

theorem childMode_fresh {m : EntryMode} {q : P1193.Word} (h : ¬∃ j, (childSpot q i (slotOf n (m.2.2.1 j))).isSome) :
    childMode n m q i = (true, signOf q i, freshMode.2.2) := ite_eq_right h

theorem childMode_old {m : EntryMode} {q : P1193.Word} (h : ∃ j, (childSpot q i (slotOf n (m.2.2.1 j))).isSome) :
    (childMode n m q i).1 = false ∧ ∀ j, (childMode n m q i).2.2.1 j =
      .inr ((childSpot q i (slotOf n (m.2.2.1 j))).elim 1 fun s => (s : ℝ) / P909.sizeAt q i) := by
  unfold childMode
  dsimp only
  rw [ite_eq_left h]
  exact ⟨rfl, fun _ => rfl⟩

theorem inherited_targetAt {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (C : EmbeddedDisk (ST1.representative x.1.1))
    (E : List ℕ) (j : ℕ) : (⟨C, c.poolKey, c.originalRim, E, 0, false, false⟩ : FanCaller (ST1.representative x.1.1)).targetAt x j =
      c.targetAt x j := rfl

/-- A label of the parent and its copy. -/
theorem label_rel {k : ℕ} {x : FiniteSample k} {C : EmbeddedDisk (ST1.representative x.1.1)} {A : SideData C} {v' : Seeds}
    (hu : ∀ q r, localKeys A.loopsMap A.births q = some r → v' q = x.2 r) {o : Option ℕ} {l' : Unit ⊕ ℝ} {t : ℕ}
    (h2 : ∀ s', o = some s' → s' < C.filling.1 ∧ C.boundary[s']? = some t) (h3 : o = none → Off C t)
    (h4 : l' = .inr (o.elim 1 fun s => (s : ℝ) / C.filling.1)) :
    LabRel (A.across v' hu) C A.cap.interior (some t) (rim A.cap)[slotOf C.filling.1 l']? := by
  rw [h4]
  cases hc : o with
  | none =>
    right
    refine ⟨t, 8 * (ST4.size A.cap.index : ℕ), rfl, ?_, h3 hc, outside_off _⟩
    change (rim A.cap)[slotOf C.filling.1 (.inr 1)]? = _
    rw [slot_one, rim_outside]
  | some s' =>
    left
    obtain ⟨h6, h7⟩ := h2 s' hc
    change (rim A.cap)[slotOf C.filling.1 (.inr ((s' : ℝ) / C.filling.1))]? = some (A.names.symm t)
    rw [slot_in h6, rim_inside h6]
    rw [P957.root_boundary A, List.getElem?_map, Option.map_eq_some_iff] at h7
    obtain ⟨r, h8, h9⟩ := h7
    rw [h8, ← h9, Equiv.symm_apply_apply]

section child
variable {q : P1193.Word}

/-- The labels which are found in the detached disk. -/
theorem elig_child {c : FanCaller (ST1.representative J.sample.1)} {lab : ℕ → Unit ⊕ ℝ}
    (hT : ∀ l, c.targetAt (J.sample, v) l = (rim J)[slotOf n (lab l)]?)
    (hE : ∀ t, t ∈ c.eligible ↔ t ∈ J.interior.boundary ∧ ∃ l, c.targetAt (J.sample, v) l = some t)
    (key : ∀ l, ∃ t, (rim J)[slotOf n (lab l)]? = some t ∧
      (∀ s', childSpot q i (slotOf n (lab l)) = some s' → s' < ev.child.filling.1 ∧ ev.child.boundary[s']? = some t ∧ t ∈ J.interior.boundary) ∧
      (childSpot q i (slotOf n (lab l)) = none → Off ev.child t)) :
    (∀ t, t ∈ c.eligible.filter (· ∈ ev.child.boundary) ↔ t ∈ ev.child.boundary ∧ ∃ l, c.targetAt (J.sample, v) l = some t) ∧
    (c.eligible.filter (· ∈ ev.child.boundary) = [] ↔ ¬∃ l, (childSpot q i (slotOf n (lab l))).isSome) := by
  have h0 : ∀ t l, t ∈ ev.child.boundary → c.targetAt (J.sample, v) l = some t →
      (childSpot q i (slotOf n (lab l))).isSome ∧ t ∈ J.interior.boundary := by
    intro t l ht hl
    obtain ⟨t', h4, h5, h6⟩ := key l
    obtain rfl : t = t' := Option.some.inj ((hl.symm.trans (hT l)).trans h4)
    cases hc : childSpot q i (slotOf n (lab l)) with
    | none => exact ((h6 hc).not_mem ht).elim
    | some s' => exact ⟨rfl, (h5 s' hc).2.2⟩
  have h1 : ∀ t, t ∈ c.eligible.filter (· ∈ ev.child.boundary) ↔ t ∈ ev.child.boundary ∧ ∃ l, c.targetAt (J.sample, v) l = some t := by
    intro t
    rw [List.mem_filter, hE, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun ⟨h, l, hl⟩ => ⟨⟨(h0 t l h hl).2, l, hl⟩, h⟩⟩
  refine ⟨h1, ?_, ?_⟩
  · rintro h ⟨l, hl'⟩
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hl'
    obtain ⟨t, h2, h3, -⟩ := key l
    have h5 := (h1 t).2 ⟨List.mem_of_getElem? (h3 s' hs').2.1, l, (hT l).trans h2⟩
    rw [h] at h5
    exact List.not_mem_nil h5
  · intro h
    refine List.eq_nil_iff_forall_not_mem.2 fun t ht => h ?_
    obtain ⟨h2, l, h3⟩ := (h1 t).1 ht
    exact ⟨l, (h0 t l h2 h3).1⟩

theorem face_mode {m : EntryMode} {s : F14.Side} {runs : List ℕ} (h : q.2[i]? = some (.face s runs)) :
    childMode n m q i = (true, (true, decide (s = .right)), freshMode.2.2) := by
  have h1 : ¬∃ j, (childSpot q i (slotOf n (m.2.2.1 j))).isSome := by
    rintro ⟨j, hj⟩
    unfold childSpot at hj
    rw [h] at hj
    split at hj
    · rename_i h2 _; cases h2
    · cases hj
  rw [childMode_fresh h1]
  unfold signOf; rw [h]

theorem entryCaller_fresh {k : ℕ} {E : Disk k} (K : JoinedDisk k E) (w : Seeds) {m : EntryMode} (h : m.1 = true) {b : Bool} (hb : m.2.1.1 = b) :
    entryCaller K w m = freshCaller (K.sample, w) K.interior b := by
  unfold entryCaller; rw [ite_eq_left h, hb]
end child

section child
variable {u u' : Seeds} {m m' : EntryMode} {A : SideData ev.child}

/-- **The detached disk is an entry**, for a face step. -/
theorem child_face {q : P1193.Word} (hJ : joinedDisk D = some J)
    (hev : (routeTrace (J.sample, v) J.interior 0 a)[i]? = some ev) (hp : 0 < ev.child.filling.1)
    (hA : joinedDisk ev.child.filling.2 = some A.cap) {v' : Seeds} (hv' : v' = entryTape A.cap u' m')
    (hqi : q.2[i]? = some ev.step) (hm' : m' = childMode n m q i)
    (hu : ∀ q r, localKeys A.loopsMap A.births q = some r → v' q = v r) {s : F14.Side} {runs : List ℕ} (hst : ev.step = .face s runs) :
    Rel (A.across (x := (J.sample, v)) v' hu) (!ev.child.blue) (detachedCaller (J.sample, v) (entryCaller J v m) ev) (entryCaller A.cap v' m') := by
  rw [hst] at hqi
  rw [face_mode hqi] at hm'
  rw [entryCaller_fresh A.cap v' (by rw [hm']) (b := true) (by rw [hm']),
    show detachedCaller (J.sample, v) (entryCaller J v m) ev = freshCaller (J.sample, v) ev.child true by unfold detachedCaller; rw [hst]]
  refine fresh_child (x := (J.sample, v)) hu true fun _ => ?_
  obtain ⟨z, hz, hza⟩ := trace_event_located (x := (J.sample, v)) _ (z := ⟨J.interior, frameAt J.interior.boundary 0 a⟩)
    (cap_located (D := ⟨n, D⟩) (J := J) (P1118.joined_exact hJ)) (List.mem_of_getElem? hev)
  have h7 := face_direction hz hza hst
  have h8 := cap_direction hA hp u' m'
  rw [← hv'] at h8
  rw [h8, hm', h7]
  cases physicalDirection (J.sample, v) ev.child.outerFlag <;> simp

/-- **The detached disk is an entry**, for a bridge step. -/
theorem child_bridge (hm : m.1 = false) (ha : 0 < aim n m) (hv : v = entryTape J u m)
    (hev : (routeTrace (J.sample, v) J.interior 0 (aim n m))[i]? = some ev) {v' : Seeds} (hv' : v' = entryTape A.cap u' m')
    {q : P1193.Word} (hq : q = (⟨aim n m - 1, n - aim n m - 1⟩, (routeTrace (J.sample, v) J.interior 0 (aim n m)).map (·.step)))
    (hqi : q.2[i]? = some ev.step) (hm' : m' = childMode n m q i) (hk : P909.sizeAt q i = ev.child.filling.1)
    (hu : ∀ q r, localKeys A.loopsMap A.births q = some r → v' q = v r) {B : F14.Side} {j : ℕ} (hst : ev.step = .bridge B j) :
    Rel (A.across (x := (J.sample, v)) v' hu) (!ev.child.blue) (detachedCaller (J.sample, v) (entryCaller J v m) ev) (entryCaller A.cap v' m') := by
  have key := fun l => label_child ha (aim_lt ha) hev hst (slotOf_le (n := n) (m.2.2.1 l))
  simp only [← hq] at key
  have hT := entry_targetAt J u v hm
  have hE := entry_elig J u v hm
  rw [← hv] at hT hE
  obtain ⟨h1, h2⟩ := elig_child hT hE key
  have hdet : detachedCaller (J.sample, v) (entryCaller J v m) ev =
      if (entryCaller J v m).eligible.filter (· ∈ ev.child.boundary) = [] then freshCaller (J.sample, v) ev.child false else
      ⟨ev.child, (entryCaller J v m).poolKey, (entryCaller J v m).originalRim,
        (entryCaller J v m).eligible.filter (· ∈ ev.child.boundary), 0, false, false⟩ := by
    unfold detachedCaller; rw [hst]
  rw [hdet]
  by_cases hs : ∃ l, (childSpot q i (slotOf n (m.2.2.1 l))).isSome
  · rw [ite_eq_right (fun h => h2.1 h hs)]
    obtain ⟨h3, h4⟩ := childMode_old hs
    rw [← hm'] at h3 h4
    rw [hk] at h4
    have hT' := entry_targetAt A.cap u' v' h3
    have hE' := entry_elig A.cap u' v' h3
    rw [← hv'] at hT' hE'
    have he' := entry_eq A.cap v' h3
    refine old_rel (x := (J.sample, v)) hu ⟨rfl, rfl, rfl, rfl⟩ (by rw [he']; exact ⟨rfl, rfl, rfl, rfl⟩) (fun l => ?_) h1 hE'
    obtain ⟨t, h5, h6, h7⟩ := key l
    change LabRel _ _ _ ((entryCaller J v m).targetAt (J.sample, v) l) _
    rw [hT l, h5]
    refine (congrArg (LabRel _ _ _ _) (hT' l)).mpr ?_
    exact label_rel (x := (J.sample, v)) hu (fun s' h => ⟨(h6 s' h).1, (h6 s' h).2.1⟩) h7 (h4 l)
  · rw [ite_eq_left (h2.2 hs)]
    rw [childMode_fresh hs, show signOf q i = (false, false) by unfold signOf; rw [hqi, hst]] at hm'
    rw [entryCaller_fresh A.cap v' (by rw [hm']) (b := false) (by rw [hm'])]
    exact fresh_child (x := (J.sample, v)) hu false (fun h => by cases h)

end child

end CriticalFK.P1589
