import CriticalFK.P1646
import CriticalFK.P875Weights
import CriticalFK.P799Boundary
import CriticalFK.P160Slots

/-! P1683: the boundary of a disk before and after ONE step, as sums of weights of its slots. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1683
open I01 S03 P872 P875

theorem total_append (l l' : List ℕ) (w : Weight) : total (l ++ l') w = total l w + total l' w := by simp [total_apply]
theorem total_cons (a : ℕ) (l : List ℕ) (w : Weight) : total (a :: l) w = w a + total l w := by simp [total_apply]
theorem total_nil (w : Weight) : total [] w = 0 := by simp [total_apply]
theorem total_perm {l l' : List ℕ} (h : l.Perm l') (w : Weight) : total l w = total l' w := by
  rw [total_apply, total_apply]; exact (h.map w).sum_eq
theorem total_reverse (l : List ℕ) (w : Weight) : total l.reverse w = total l w := total_perm (List.reverse_perm l) w

variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}

theorem slots_perm {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} (h : z.Valid) : z.disk.boundary.Perm z.frame.slots := by
  obtain ⟨-, -, i, hi⟩ := h
  exact (List.rotate_perm _ i).symm.trans (hi ▸ List.reverse_perm _)

theorem frame_total {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} (h : z.Valid) (w : Weight) :
    total z.disk.boundary w = w z.frame.target + w z.frame.active + (total (z.frame.sideList .left) w + total (z.frame.sideList .right) w) := by
  rw [total_perm (slots_perm h)]
  simp only [S08.SlotFrame.slots, total_cons, total_append, total_reverse, total_nil, S08.SlotFrame.sideList]
  ring

theorem bridge_slots {b b' : S08.SlotFrame} {s : F14.Side} {j p : ℕ} (hn : b.Valid) (h : S08.bridgeSlots b s j p = some b') :
    ∃ d ∈ b.slots, d ∉ b'.slots ∧ d ∉ P799.bridgeList b s j ∧ ∀ w : Weight,
      total b.slots w = total b'.slots w + total (P799.bridgeList b s j) w + w d + w b.active := by
  rw [P160.bridge_eq] at h
  split_ifs at h with h1 h2
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, a, ha, h⟩ := h
  split_ifs at h with h3
  cases h
  have key : b.sideList s = (b.sideList s).take ((b.sideList s).length - j - 2) ++
      a :: d :: (b.sideList s).drop ((b.sideList s).length - j) := by
    conv_lhs => rw [← List.take_append_drop ((b.sideList s).length - j - 2) (b.sideList s)]
    congr 1
    obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨g3, g4⟩ := List.getElem?_eq_some_iff.1 hd
    have e1 : (b.sideList s).length - j - 2 + 1 = (b.sideList s).length - j - 1 := by omega
    have e2 : (b.sideList s).length - j - 1 + 1 = (b.sideList s).length - j := by omega
    rw [List.drop_eq_getElem_cons g1, g2, e1, List.drop_eq_getElem_cons g3, g4, e2]
  refine ⟨d, ?_⟩
  unfold P799.bridgeList
  clear h1 h2 h3 hd ha
  generalize (b.sideList s).take ((b.sideList s).length - j - 2) = u at *
  generalize (b.sideList s).drop ((b.sideList s).length - j) = v at *
  obtain ⟨t, g, l, r⟩ := b
  unfold S08.SlotFrame.Valid at hn
  cases s with
  | left =>
    change l = _ at key
    subst key
    simp only [S08.SlotFrame.slots, S08.SlotFrame.replace] at hn ⊢
    refine ⟨by simp, ?_, ?_, fun w => ?_⟩
    · simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, List.mem_reverse] at hn ⊢
      grind
    · simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, List.mem_reverse] at hn ⊢
      grind
    · simp only [total_cons, total_append, total_reverse, total_nil]; ring
  | right =>
    change r = _ at key
    subst key
    simp only [S08.SlotFrame.slots, S08.SlotFrame.replace] at hn ⊢
    rw [← List.nodup_reverse] at hn
    simp only [List.reverse_cons, List.reverse_append, List.reverse_reverse, List.reverse_nil] at hn
    refine ⟨by simp, ?_, ?_, fun w => ?_⟩
    · simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, List.mem_reverse] at hn ⊢
      grind
    · simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, List.mem_reverse] at hn ⊢
      grind
    · simp only [total_cons, total_append, total_reverse, total_nil]; ring

/-- The slots glued by a bridge: the active one and one more. -/
theorem bridge_total (h : IsPeelEvent x z e) {s j} (hs : e.step = .bridge s j) :
    ∃ d ∈ z.disk.boundary, d ∉ e.after.disk.boundary ∧ d ∉ e.child.boundary ∧ ∀ w : Weight,
      total z.disk.boundary w = total e.after.disk.boundary w + total e.child.boundary w + w d + w z.frame.active := by
  have hc := P799.bridgeBoundaries_of k x z e h s j hs
  obtain ⟨hz, hw, happ, -, hm⟩ := h
  have pz := slots_perm hz
  have pw := slots_perm hw
  rw [hs] at hm
  cases hi : e.instruction with
  | face => rw [hi] at hm; exact hm.elim
  | bridge s' j' p =>
    rw [hi] at hm happ
    obtain ⟨rfl, rfl, -⟩ := hm
    simp only [pz.mem_iff, pw.mem_iff, total_perm pz, total_perm pw, hc]
    exact bridge_slots hz.2.1 happ

theorem total_take (l : List ℕ) (w : Weight) : ∀ n ≤ l.length,
    total (l.take n) w = ∑ i ∈ Finset.range n, w (l[i]?.getD 0) := by
  intro n
  induction n with
  | zero => simp [total_nil]
  | succ n ih =>
    intro hn
    rw [Finset.sum_range_succ, ← ih (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega : n < l.length), total_append]
    simp [total_cons, total_nil]

/-- The survivor of a face step: the new slots, and the old ones without the active one. -/
theorem face_total (h : IsPeelEvent x z e) (hx : Exact z.disk) (hS : P874.Split z e.child e.after.disk (exposedOperation x z e))
    {s runs} (hs : e.step = .face s runs) (w : Weight) :
    total e.after.disk.boundary w + w z.frame.active = total z.disk.boundary w +
      ∑ i ∈ Finset.range (runs.length - 1), w (e.after.disk.boundary[i]?.getD 0) := by
  have hF := P1172.event_face h hs
  have hp := P874.valid_pos h.1
  have new {m v} := P1646.new_slots (m := m) (v := v) hx h.1.1 h.2.1.1 hF hp
  obtain ⟨hpos, hsum, hq, -⟩ := hF
  have l1 := P656.boundary_length e.after.disk
  have l2 := P656.boundary_length z.disk
  have n1 := P656.boundary_nodup e.after.disk h.2.1.1
  have n2 := P656.boundary_nodup z.disk h.1.1
  have ha : z.frame.active ∈ z.disk.boundary := P874.active_boundary h.1
  have ha' : z.frame.active ∉ e.after.disk.boundary := by
    rw [P656.boundary_mem]
    rintro ⟨i, -, d, -, hd⟩
    exact hS.slot _ (.inr ⟨d, rfl⟩) hd
  have hperm : (z.frame.active :: e.after.disk.boundary.drop (runs.length - 1)).Perm z.disk.boundary := by
    refine List.Subperm.perm_of_length_le (List.subperm_of_subset ?_ ?_) ?_
    · exact List.nodup_cons.2 ⟨fun h => ha' (List.mem_of_mem_drop h), n1.sublist (List.drop_sublist _ _)⟩
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ha
      · obtain ⟨m, hm⟩ := List.getElem?_of_mem hv
        rw [List.getElem?_drop] at hm
        by_contra hn
        have := (new hm).1 hn
        omega
    · simp only [List.length_cons, List.length_drop]; omega
  rw [← total_perm hperm, total_cons, ← total_take _ _ _ (by omega)]
  conv_lhs => rw [← List.take_append_drop (runs.length - 1) e.after.disk.boundary]
  rw [total_append]; ring

/-- Outer labels of the ring are not on the boundary of the disk cut off. -/
theorem outer_off (hz : Function.Injective z.disk.dart) {lo hi l : ℕ}
    (h : l ∈ ((facePanel x z e).interface lo hi true).map Prod.fst) : l ∉ e.child.boundary := by
  obtain ⟨⟨l, b⟩, h', rfl⟩ := List.mem_map.1 h
  have h1 := List.mem_zipIdx h'
  obtain ⟨i, hi, hl⟩ := List.mem_filterMap.mp (List.mem_of_getElem h1.2.2.symm)
  have ho : (facePanel x z e).outerBase i = true := by
    have := (List.mem_filter.mp hi).2
    simp only [decide_eq_true_eq] at this
    exact this.2.2
  have key : ∀ r : RingPanel (ST1.representative x.1.1), r = facePanel x z e → ∀ i : Fin r.length,
      r.outerBase i = true → r.label i = some l → l ∉ e.child.boundary := by
    intro r hr
    unfold facePanel at hr
    split at hr
    · subst hr; exact fun i => i.elim0
    next s runs hs =>
    by_cases hex : ∃ g, FacePanelIdentification x z s runs e.child e.after.disk g
    swap
    · have hr' := hr.trans (dif_neg hex)
      subst hr'; exact fun i => i.elim0
    have hr' := hr.trans (dif_pos hex)
    clear hr
    subst hr'
    intro i ho hl
    dsimp only at ho hl
    obtain ⟨b, hb, hb'⟩ := Option.map_eq_some_iff.mp hl
    rw [P656.boundary_mem]
    rintro ⟨-, -, d, -, hd⟩
    rw [hex.choose_spec.2.1 d, ← hb'] at hd
    have h2 := hex.choose.injective (hz (P656.sideNumber_injective hd))
    unfold faceBase at hb
    dsimp only at hb
    rw [if_pos (by simpa using ho)] at hb
    split_ifs at hb
    · cases hb; simp at h2
    · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hb
      simp at h2
  exact key _ rfl i ho hl

end CriticalFK.P1683
