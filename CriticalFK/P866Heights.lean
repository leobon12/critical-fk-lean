import CriticalFK.P872Geometry
import CriticalFK.P1232Old
import CriticalFK.P1118Pieces
import CriticalFK.P669Consumption
import CriticalFK.I01DefsSlotChart

/-! P866: in one caller a slot keeps its height above the target until it is consumed, and a consumed slot
never comes back. Tool for Gap6, Gap7, Gap8 of `P866Plan`: the distance of a slot from the active
slot changes exactly by the change of the length of its side. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P866
open I01 S03 S08 P872

variable {x : PalmSample} {a : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

theorem slots_boundary {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} (hz : z.Valid) (l : ℕ) :
    l ∈ z.frame.slots ↔ l ∈ z.disk.boundary := by
  obtain ⟨-, -, i, hi⟩ := hz
  rw [← List.mem_reverse, hi, List.mem_rotate]

theorem old_at_self {k : ℕ+} {M : ST1.Decorated k} {D : EmbeddedDisk M}
    (hD : Function.Injective D.dart) : P799.OldBoundary D.boundary D := by
  intro d hd
  obtain ⟨i, -, d', h1, h2⟩ := (P656.boundary_mem D).mp hd
  rw [← hD (P656.sideNumber_injective h2)]
  exact ⟨i, h1⟩

section caller
variable (hc : mosaicCaller x a = some c)
include hc

theorem old_later {i j : ℕ} (hij : i ≤ j) {y w} (hy : mosaicState x a i = some y)
    (hw : mosaicState x a j = some w) : P799.OldBoundary y.disk.boundary w.disk := by
  induction j generalizing w with
  | zero =>
    obtain rfl : i = 0 := by omega
    cases hy.symm.trans hw
    exact old_at_self (P1118.state_fit hy).injective
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · have hw' := hw
      rw [P874.requestState_eq hc] at hw'
      simp only [P874.stateAt, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hw'
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hw'
      obtain ⟨z, hz, hv, -⟩ := step_data hc he
      exact P799.oldBoundary_after hv (ih (by omega) hz)
    · obtain rfl : i = j + 1 := by omega
      cases hy.symm.trans hw
      exact old_at_self (P1118.state_fit hy).injective

/-- A slot which is gone does not come back. -/
theorem slot_between {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) {y z w} (hy : mosaicState x a i = some y)
    (hz : mosaicState x a j = some z) (hw : mosaicState x a l = some w) {v : ℕ}
    (hv : v ∈ y.disk.boundary) (hv' : v ∈ w.disk.boundary) : v ∈ z.disk.boundary := by
  obtain ⟨i', -, d, h1, h2⟩ := (P656.boundary_mem _).mp hv'
  obtain ⟨d', hd'⟩ := (state_anti hc hjl hz hw).2 ⟨d, rfl⟩
  have hl : sideNumber (z.disk.dart d') = v := by rw [hd', h2]
  exact hl ▸ P1232.mem_of_slot (old_later hc hij hy hz d' (hl ▸ hv))

/-- MAIN TOOL. A slot of a side list which is still on the boundary later has the same height in the
same list, or it is the active slot and its height is the length of that list. -/
theorem height_kept {i j : ℕ} (hij : i ≤ j) {y w} (hy : mosaicState x a i = some y)
    (hw : mosaicState x a j = some w) {s : F14.Side} {v : ℕ} (hv : v ∈ y.frame.sideList s)
    (hv' : v ∈ w.disk.boundary) (hvb : v ∈ y.disk.boundary) :
    (v ∈ w.frame.sideList s ∧ (w.frame.sideList s).idxOf v = (y.frame.sideList s).idxOf v) ∨
      (v = w.frame.active ∧ (w.frame.sideList s).length = (y.frame.sideList s).idxOf v) := by
  induction j generalizing w with
  | zero =>
    obtain rfl : i = 0 := by omega
    cases hy.symm.trans hw
    exact .inl ⟨hv, rfl⟩
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    swap
    · obtain rfl : i = j + 1 := by omega
      cases hy.symm.trans hw
      exact .inl ⟨hv, rfl⟩
    have hw' := hw
    rw [P874.requestState_eq hc] at hw'
    simp only [P874.stateAt, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hw'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hw'
    obtain ⟨z, hz, hp, -⟩ := step_data hc he
    have hvz : v ∈ z.disk.boundary := slot_between hc (by omega) (Nat.le_succ j) hy hz hw hvb hv'
    have hins : applySlot z.frame e.instruction = some e.after.frame := hp.2.2.1
    have hnew : ∀ s' k xs o, e.instruction = .face s' k xs o → v ∉ xs := by
      intro s' k xs o hi hx
      have hm := hp.2.2.2.2
      rw [hi] at hm
      cases hs : e.step with
      | bridge => rw [hs] at hm; exact hm.elim
      | face => rw [hs] at hm; exact (hm.2.2.2.1 v hx).2 hvz
    have hsl : v ∈ e.after.frame.slots := (slots_boundary hp.2.1 v).mpr hv'
    have hzv : z.frame.Valid := hp.1.2.1
    have hav : e.after.frame.Valid := hp.2.1.2.1
    obtain ⟨t, ht, ho, hstep⟩ := P669.step_cases hins
    rcases ih (by omega) hz hvz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- the slot is on the side `s` before the step
      have hnt : v ≠ z.frame.target := by
        rintro rfl
        unfold SlotFrame.Valid SlotFrame.slots at hzv
        cases s <;> simp_all [SlotFrame.sideList]
      rcases (P669.mem_slots _ v s).mp hsl with h3 | h3 | h3 | h3
      · exact absurd (h3.trans ht) hnt
      · -- it becomes active
        right
        refine ⟨h3, ?_⟩
        have hside : s = t := by
          by_contra hne
          have hst : s = t.other := by cases s <;> cases t <;> simp_all [F14.Side.other]
          subst hst
          exact P669.active_notMem hav t.other (by rw [ho, ← h3]; exact h1)
        subst hside
        have idx : ∀ i, (z.frame.sideList s)[i]? = some v → (z.frame.sideList s).idxOf v = i := by
          intro i hi
          obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hi
          rw [← he]
          exact (P669.side_nodup hzv s).idxOf_getElem i hlt
        rw [← h2]
        rcases hstep with ⟨k, p, -, hj, -, ha, hl⟩ | ⟨k, xs, o, -, ha, hl⟩ | ⟨k, xs, o, hi, ha, -⟩
        · rw [← h3] at ha
          rw [idx _ ha, hl, List.length_take]; omega
        · rw [← h3, List.getLast?_eq_getElem?] at ha
          rw [idx _ ha, hl, List.length_dropLast]
        · exact absurd (h3 ▸ ha) (hnew _ _ _ _ hi)
      · exact .inl ⟨h3, (P669.idx_step hins s h1 h3).trans h2⟩
      · -- it cannot change the side
        exfalso
        by_cases hst : s = t
        · subst hst
          rw [ho] at h3
          exact P669.side_disjoint hzv s h1 h3
        · have hst' : s = t.other := by cases s <;> cases t <;> simp_all [F14.Side.other]
          subst hst'
          rw [← ho] at h1
          exact P669.side_disjoint hav t.other h1 h3
    · -- the active slot is consumed by the step
      exfalso
      have hna : ∀ r, v ∉ z.frame.sideList r := fun r => h1 ▸ P669.active_notMem hzv r
      have hnt : v ≠ z.frame.target := by
        rintro rfl
        unfold SlotFrame.Valid SlotFrame.slots at hzv
        simp_all
      rcases (P669.mem_slots _ v t).mp hsl with h3 | h3 | h3 | h3
      · exact hnt (h3.trans ht)
      · rcases hstep with ⟨k, p, -, -, -, ha, -⟩ | ⟨k, xs, o, -, ha, -⟩ | ⟨k, xs, o, hi, ha, -⟩
        · exact hna t (h3 ▸ List.mem_of_getElem? ha)
        · exact hna t (h3 ▸ List.mem_of_getLast? ha)
        · exact hnew _ _ _ _ hi (h3 ▸ ha)
      · rcases hstep with ⟨k, p, -, -, -, -, hl⟩ | ⟨k, xs, o, -, -, hl⟩ | ⟨k, xs, o, hi, -, hl⟩
        · exact hna t (List.mem_of_mem_take (hl ▸ h3))
        · exact hna t (List.mem_of_mem_dropLast (hl ▸ h3))
        · rcases List.mem_append.mp (hl ▸ h3) with h4 | h4
          · exact hna t h4
          · exact hnew _ _ _ _ hi (List.mem_of_mem_dropLast h4)
      · exact hna t.other (ho ▸ h3)

end caller

/-- The distance of a slot from the active slot, as in `sideLabels`: the active slot has distance 0. -/
theorem sideLabels_dist {b : SlotFrame} (hb : b.Valid) (s : F14.Side) {v d : ℕ}
    (h : (v, d) ∈ sideLabels b s) :
    (v = b.active ∧ d = 0) ∨
      (v ∈ b.sideList s ∧ d + (b.sideList s).idxOf v = (b.sideList s).length) := by
  rw [sideLabels, List.mk_mem_zipIdx_iff_getElem?] at h
  cases d with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; exact .inl ⟨h.symm, rfl⟩
  | succ d =>
    right
    rw [List.getElem?_cons_succ] at h
    obtain ⟨hd, he⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.length_reverse] at hd
    rw [List.getElem_reverse] at he
    have hm : v ∈ b.sideList s := he ▸ List.getElem_mem _
    refine ⟨hm, ?_⟩
    rw [← he, (P669.side_nodup hb s).idxOf_getElem]
    omega

#print axioms height_kept
#print axioms sideLabels_dist
end CriticalFK.P866
