import CriticalFK.S21StatementsWitness
import CriticalFK.P392Slots

/-! P669: U11.1-Consumption (p. 198). No hypotheses. -/
noncomputable section
namespace CriticalFK.P669
open CriticalFK.F14 CriticalFK.S08 CriticalFK.S21

/-- What one exact move does to the chosen side list. -/
theorem step_cases {b c : SlotFrame} {m : SlotInstruction} (h : applySlot b m = some c) :
    ∃ s : Side, c.target = b.target ∧ c.sideList s.other = b.sideList s.other ∧
      ((∃ j p, m = .bridge s j p ∧ j + 2 ≤ (b.sideList s).length ∧
          (b.sideList s)[(b.sideList s).length - j - 1]? = some p ∧
          (b.sideList s)[(b.sideList s).length - j - 2]? = some c.active ∧
          c.sideList s = (b.sideList s).take ((b.sideList s).length - j - 2)) ∨
        (∃ k xs o, m = .face s k xs o ∧ (b.sideList s).getLast? = some c.active ∧
          c.sideList s = (b.sideList s).dropLast) ∨
        (∃ k xs o, m = .face s k xs o ∧ c.active ∈ xs ∧
          c.sideList s = b.sideList s ++ xs.dropLast)) := by
  cases m with
  | bridge s j p =>
    refine ⟨s, ?_⟩
    change bridgeSlots b s j p = some c at h
    rw [P160.bridge_eq] at h
    split_ifs at h with ht hj
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, a, ha, h⟩ := h
    split_ifs at h with hq
    cases h
    refine ⟨by cases s <;> rfl, P392.replace_other .., Or.inl ⟨j, p, rfl, hj, ?_, ?_,
      P392.replace_side ..⟩⟩
    · rw [hd, hq.1]
    · rw [ha]; cases s <;> rfl
  | face s k xs o =>
    refine ⟨s, ?_⟩
    change faceSlots b s k xs o = some c at h
    rw [P160.face_eq] at h
    split_ifs at h with ht hk hx hx
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, h⟩ := h
      split_ifs at h with hq
      cases h
      refine ⟨by cases s <;> rfl, P392.replace_other .., Or.inr (Or.inl ⟨k, xs, o, rfl, ?_,
        P392.replace_side ..⟩)⟩
      rw [ha]; cases s <;> rfl
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, h⟩ := h
      cases h
      refine ⟨by cases s <;> rfl, P392.replace_other .., Or.inr (Or.inr ⟨k, xs, o, rfl, ?_,
        P392.replace_side ..⟩)⟩
      have := List.mem_of_getLast? ha
      cases s <;> exact this

theorem mem_slots (b : SlotFrame) (z : ℕ) (s : Side) :
    z ∈ b.slots ↔ z = b.target ∨ z = b.active ∨ z ∈ b.sideList s ∨ z ∈ b.sideList s.other := by
  cases s <;> simp [SlotFrame.slots, SlotFrame.sideList, Side.other] <;> tauto

theorem side_nodup {b : SlotFrame} (h : b.Valid) (s : Side) : (b.sideList s).Nodup := by
  unfold SlotFrame.Valid SlotFrame.slots at h
  simp only [List.nodup_cons, List.nodup_append, List.nodup_reverse] at h
  cases s
  · exact h.2.1.1
  · exact h.2.2.1

theorem active_notMem {b : SlotFrame} (h : b.Valid) (s : Side) : b.active ∉ b.sideList s := by
  unfold SlotFrame.Valid SlotFrame.slots at h
  simp only [List.nodup_cons, List.nodup_append, List.nodup_reverse, List.mem_append,
    List.mem_singleton, List.mem_reverse] at h
  intro hm
  cases s
  · exact h.2.1.2.2 _ hm _ rfl rfl
  · exact h.2.2.2 _ (Or.inr rfl) _ hm rfl

theorem side_disjoint {b : SlotFrame} (h : b.Valid) (s : Side) {z : ℕ}
    (h1 : z ∈ b.sideList s) : z ∉ b.sideList s.other := by
  unfold SlotFrame.Valid SlotFrame.slots at h
  simp only [List.nodup_cons, List.nodup_append, List.nodup_reverse, List.mem_append,
    List.mem_singleton, List.mem_reverse] at h
  intro h2
  cases s
  · exact h.2.2.2 _ (Or.inl h1) _ h2 rfl
  · exact h.2.2.2 _ (Or.inl h2) _ h1 rfl

/-- An occurrence which is no replacement of the move cannot come back. -/
theorem no_return {b c : SlotFrame} {m : SlotInstruction} (h : applySlot b m = some c) {z : ℕ}
    (hm : ∀ s k xs o, m = .face s k xs o → z ∉ xs) (hz : z ∈ c.slots) : z ∈ b.slots := by
  obtain ⟨s, ht, ho, hc⟩ := step_cases h
  rw [mem_slots _ _ s, ho, ht] at hz
  rw [mem_slots _ _ s]
  rcases hz with hz | hz | hz | hz
  · exact Or.inl hz
  · subst hz
    rcases hc with ⟨j, p, _, _, _, ha, _⟩ | ⟨k, xs, o, _, ha, _⟩ | ⟨k, xs, o, he, ha, _⟩
    · exact Or.inr (Or.inr (Or.inl (List.mem_of_getElem? ha)))
    · exact Or.inr (Or.inr (Or.inl (List.mem_of_getLast? ha)))
    · exact absurd ha (hm _ _ _ _ he)
  · rcases hc with ⟨j, p, _, _, _, _, hl⟩ | ⟨k, xs, o, _, _, hl⟩ | ⟨k, xs, o, he, _, hl⟩
    · rw [hl] at hz; exact Or.inr (Or.inr (Or.inl (List.mem_of_mem_take hz)))
    · rw [hl] at hz; exact Or.inr (Or.inr (Or.inl (List.mem_of_mem_dropLast hz)))
    · rw [hl, List.mem_append] at hz
      rcases hz with hz | hz
      · exact Or.inr (Or.inr (Or.inl hz))
      · exact absurd (List.mem_of_mem_dropLast hz) (hm _ _ _ _ he)
  · exact Or.inr (Or.inr (Or.inr hz))

/-- The address of a slot counted from the target does not change while the slot stays. -/
theorem idx_step {b c : SlotFrame} {m : SlotInstruction} (h : applySlot b m = some c)
    (side : Side) {z : ℕ} (hb : z ∈ b.sideList side) (hc : z ∈ c.sideList side) :
    (c.sideList side).idxOf z = (b.sideList side).idxOf z := by
  obtain ⟨s, _, ho, hs⟩ := step_cases h
  have pre : ∀ xs ys : List ℕ, xs <+: ys → z ∈ xs → xs.idxOf z = ys.idxOf z := by
    rintro xs _ ⟨r, rfl⟩ hz
    rw [List.idxOf_append_of_mem hz]
  have hcase : side = s ∨ side = s.other := by
    cases s <;> cases side <;> simp [Side.other]
  rcases hcase with rfl | rfl
  · rcases hs with ⟨j, p, _, _, _, _, hl⟩ | ⟨k, xs, o, _, _, hl⟩ | ⟨k, xs, o, _, _, hl⟩
    · exact pre _ _ (hl ▸ List.take_prefix _ _) hc
    · exact pre _ _ (hl ▸ List.dropLast_prefix _) hc
    · exact (pre _ _ (hl ▸ List.prefix_append _ _) hb).symm
  · rw [ho]

/-- At its consumption the list is cut at the slot, or at the slot next to it. -/
theorem consume_step {b c : SlotFrame} {m : SlotInstruction} (h : applySlot b m = some c)
    (vb : b.Valid) (vc : c.Valid) (side : Side) {z : ℕ} (hz : z ∈ b.sideList side)
    (hu : Consumes c z m) :
    (c.sideList side).length = (b.sideList side).idxOf z ∨
      (c.sideList side).length + 1 = (b.sideList side).idxOf z := by
  obtain ⟨s, _, ho, hs⟩ := step_cases h
  have idx : ∀ i, (b.sideList side)[i]? = some z → (b.sideList side).idxOf z = i := by
    intro i hi
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hi
    rw [← he]
    exact (side_nodup vb side).idxOf_getElem i hlt
  have hcase : side = s ∨ side = s.other := by
    cases s <;> cases side <;> simp [Side.other]
  rcases hcase with rfl | rfl
  · rcases hs with ⟨j, p, rfl, hj, hp, ha, hl⟩ | ⟨k, xs, o, rfl, ha, hl⟩ | ⟨k, xs, o, rfl, _, hl⟩
    · rcases hu with hu | hu
      · rw [hu] at ha
        rw [idx _ ha, hl, List.length_take]; omega
      · rw [hu] at hp
        rw [idx _ hp, hl, List.length_take]; omega
    · have hu : c.active = z := hu
      rw [hu, List.getLast?_eq_getElem?] at ha
      rw [idx _ ha, hl, List.length_dropLast]; omega
    · have hu : c.active = z := hu
      exact absurd (by rw [hl, hu]; exact List.mem_append_left _ hz) (active_notMem vc side)
  · exfalso
    have ha : c.active ≠ z := fun e => active_notMem vc s.other (by rw [ho, e]; exact hz)
    rcases hs with ⟨j, p, rfl, hj, hp, _, _⟩ | ⟨k, xs, o, rfl, _, _⟩ | ⟨k, xs, o, rfl, _, _⟩
    · rcases hu with hu | hu
      · exact ha hu
      · rw [hu] at hp
        exact side_disjoint vb s (List.mem_of_getElem? hp) hz
    · exact ha hu
    · exact ha hu

/-- Telescoping of the length increments. -/
theorem partialSum_incr {n : ℕ} (l : Fin (n + 1) → ℤ) : ∀ t (ht : t ≤ n),
    F10.partialSum (fun k : Fin n => l k.succ - l k.castSucc) t =
      l ⟨t, by omega⟩ - l 0 := by
  intro t
  induction t with
  | zero => intro _; simp [F10.partialSum]
  | succ t ih =>
    intro ht
    have h : F10.partialSum (fun k : Fin n => l k.succ - l k.castSucc) (t + 1) =
        F10.partialSum (fun k : Fin n => l k.succ - l k.castSucc) t +
          (l ⟨t + 1, by omega⟩ - l ⟨t, by omega⟩) := by
      unfold F10.partialSum
      have e : ∀ i : Fin n, (if i.val < t + 1 then l i.succ - l i.castSucc else 0) =
          (if i.val < t then l i.succ - l i.castSucc else 0) +
            (if i = ⟨t, by omega⟩ then l i.succ - l i.castSucc else 0) := by
        intro i
        by_cases h1 : i.val < t
        · rw [if_pos h1, if_pos (by omega), if_neg (fun h => by simp [h] at h1), add_zero]
        · by_cases h2 : i = ⟨t, by omega⟩
          · rw [if_neg h1, if_pos h2, if_pos (by simp [h2]), zero_add]
          · have h3 : i.val ≠ t := fun h => h2 (Fin.ext h)
            rw [if_neg h1, if_neg h2, if_neg (by omega), add_zero]
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _)]
      rfl
    rw [h, ih (by omega)]
    ring

theorem U11_1_Consumption_of : CriticalFK.S21.U11_1_Consumption := by
  intro n frames moves hstep hval hfresh side z hz
  refine ⟨?_, ?_⟩
  · intro t hstay hcons
    set l : Fin (n + 1) → ℤ := fun u => (((frames u).sideList side).length : ℤ) with hl
    have hidx : ∀ u (hu : u ≤ t.val), ((frames ⟨u, by omega⟩).sideList side).idxOf z =
        ((frames 0).sideList side).idxOf z := by
      intro u
      induction u with
      | zero => intro _; rfl
      | succ u ih =>
        intro hu
        rw [← ih (by omega)]
        exact idx_step (hstep ⟨u, by omega⟩) side (hstay ⟨u, by omega⟩ (by simp; omega))
          (hstay ⟨u + 1, by omega⟩ hu)
    have hlen : ∀ u (hu : u ≤ t.val), ((frames 0).sideList side).idxOf z <
        ((frames ⟨u, by omega⟩).sideList side).length := by
      intro u hu
      rw [← hidx u hu]
      exact List.idxOf_lt_length_iff.2 (hstay ⟨u, by omega⟩ hu)
    have hend := consume_step (hstep t) (hval _) (hval _) side (hstay t.castSucc le_rfl) hcons
    have he : ((frames t.castSucc).sideList side).idxOf z =
        ((frames 0).sideList side).idxOf z := hidx t.val le_rfl
    rw [he] at hend
    intro x w
    have hw : ∀ u (hu : u ≤ n), F10.partialSum w u = l ⟨u, by omega⟩ - l 0 :=
      partialSum_incr l
    have hrec : ∀ u : ℕ, u < t.val + 1 → F10.partialSum w (t.val + 1) < F10.partialSum w u := by
      intro u hu
      rw [hw _ (by omega), hw _ (by omega)]
      have h1 := hlen u (by omega)
      have h2 : l ⟨t.val + 1, by omega⟩ = (((frames t.succ).sideList side).length : ℤ) := rfl
      have h3 : l ⟨u, by omega⟩ = (((frames ⟨u, by omega⟩).sideList side).length : ℤ) := rfl
      rw [h2, h3]
      omega
    have hdepth : x ≤ -(F10.partialSum w (t.val + 1) : ℝ) ∧
        -(F10.partialSum w (t.val + 1) : ℝ) ≤ x + 1 := by
      rw [hw _ (by omega)]
      have h2 : l ⟨t.val + 1, by omega⟩ = (((frames t.succ).sideList side).length : ℤ) := rfl
      have h3 : l 0 = (((frames 0).sideList side).length : ℤ) := rfl
      have hx : x = (((frames 0).sideList side).length : ℝ) -
        ((frames 0).sideList side).idxOf z := rfl
      rw [h2, h3, hx]
      push_cast
      rcases hend with h | h
      · have h' : (((frames t.succ).sideList side).length : ℝ) =
          ((frames 0).sideList side).idxOf z := by exact_mod_cast h
        constructor <;> linarith
      · have h' : (((frames t.succ).sideList side).length : ℝ) + 1 =
          ((frames 0).sideList side).idxOf z := by exact_mod_cast h
        constructor <;> linarith
    refine ⟨⟨t.val + 1, by omega, by omega, hrec, by linarith, hdepth.2⟩, ?_⟩
    intro y width hy
    obtain ⟨h1, h2⟩ := abs_le.1 hy
    exact ⟨t.val + 1, by omega, by omega, hrec, by linarith, by linarith⟩
  · intro t u htu hnot
    have hz0 : z ∈ (frames 0).slots := by
      rw [mem_slots _ _ side]; exact Or.inr (Or.inr (Or.inl hz))
    have main : ∀ k (hk : k ≤ n), t.val ≤ k → z ∉ (frames ⟨k, by omega⟩).slots := by
      intro k
      induction k with
      | zero => intro _ h; rwa [show (⟨0, by omega⟩ : Fin (n + 1)) = t from Fin.ext (by simp; omega)]
      | succ k ih =>
        intro hk h
        rcases Nat.lt_or_ge t.val (k + 1) with h' | h'
        · intro hm
          refine ih (by omega) (by omega) (no_return (hstep ⟨k, by omega⟩) ?_ hm)
          intro s d xs o e hx
          have hf := hfresh ⟨k, by omega⟩
          rw [e] at hf
          exact hf z hx hz0
        · rwa [show (⟨k + 1, by omega⟩ : Fin (n + 1)) = t from Fin.ext (by simp; omega)]
    exact main u.val (by omega) htu

end CriticalFK.P669

#print axioms CriticalFK.P669.U11_1_Consumption_of
