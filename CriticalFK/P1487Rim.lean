import CriticalFK.P579PlanDefs
import CriticalFK.P874Cell
import CriticalFK.P1284Final
import CriticalFK.P872Step

/-! P1487: an edge or a flag which is not inside of an embedded disk meets its cell on the rim only. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1487
open I01 S03 ST1 P490 P506 P874

variable {n : ℕ+} {M : ST1.Decorated n}

/-- All boundary slots, as in `P579.DrawnTrace.rim`. -/
def rim (E : EmbeddedDisk M) : Set (FlagSphere M.1.val) := ⋃ i, E.slotTrace i

theorem slotTrace_some {E : EmbeddedDisk M} {i : ℕ} {a} (h : boundaryDart E.filling.2 i = some a) :
    E.slotTrace i = tutteSideTrace M (E.dart a) := by simp [EmbeddedDisk.slotTrace, h]

theorem slot_rim {E : EmbeddedDisk M} {a} (h : Slot E.filling.2 a) : tutteSideTrace M (E.dart a) ⊆ rim E := by
  obtain ⟨i, hi⟩ := h
  rw [← slotTrace_some hi]
  exact subset_iUnion (fun i => E.slotTrace i) i

theorem good {E : EmbeddedDisk M} (h : DiskGeometry E) : Good E :=
  ⟨h.crossed, fun a ha => h.next a ((P1284.not_slot_iff a).1 fun hs => hs.uncrossed ha)⟩

/-- The base of an inner triangle is an inner dart. -/
theorem base {E : EmbeddedDisk M} (h : DiskGeometry E) {u : Flag n} (hu : Has E u) :
    ∃ c, E.dart c = .inr (triangleOf M u) ∧ ¬ Slot E.filling.2 c := by
  obtain ⟨a, ha⟩ := hu
  have hs : ¬ Slot E.filling.2 a := fun hs => hs.uncrossed ((h.crossed a).2 ⟨u, ha⟩)
  have h1 := h.next a ((P1284.not_slot_iff a).1 hs)
  rw [ha] at h1
  have hs1 : ¬ Slot E.filling.2 (diskNext E.filling.2 a) := fun h => hs (slot_of_next h)
  rcases P84.next_cases M u with ⟨h2, h3⟩ | ⟨h2, -⟩
  · rw [h2] at h1
    have h4 := h.next _ ((P1284.not_slot_iff _).1 hs1)
    rw [h1, h3] at h4
    exact ⟨_, h4, fun h => hs1 (slot_of_next h)⟩
  · exact ⟨_, h1.trans h2, hs1⟩

theorem tri_has {E : EmbeddedDisk M} (h : DiskGeometry E) {u v : Flag n} (huv : triangleOf M u = triangleOf M v)
    (hu : Has E u) : Has E v := by
  rcases triangle_flags huv with rfl | rfl
  · exact hu
  · obtain ⟨a, ha⟩ := hu; exact (good h).has_seam ha

theorem inner_base {E : EmbeddedDisk M} (h : DiskGeometry E) {a} {q} (ha : E.dart a = .inr q)
    (hs : ¬ Slot E.filling.2 a) : Has E (triangleFlag M q) :=
  ⟨_, (h.next a ((P1284.not_slot_iff a).1 hs)).trans (by rw [ha]; rfl)⟩

theorem inner_of_has {E : EmbeddedDisk M} (h : DiskGeometry E) {a} {q} (ha : E.dart a = .inr q)
    (hq : Has E (triangleFlag M q)) : ¬ Slot E.filling.2 a := by
  obtain ⟨c, hc, hs⟩ := base h hq
  rw [P70.triangleOf_triangleFlag, ← ha] at hc
  rwa [← h.injective hc]

theorem trace_flip (s : TutteSide M) : tutteSideTrace M (tutteFlip M s) = tutteSideTrace M s := by
  rcases s with t | q
  · ext x; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, (glue_eq M t 1 hp).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, glue_eq M t 1 hp⟩
  · exact P872.base_flip q

theorem mem_base_trace {u : Flag n} {p : Triangle} {i : Fin 3} (hi : barycentric p i = 0)
    (h : (P84.Occ M u ∧ i = 2) ∨ (¬ P84.Occ M u ∧ i = 0)) :
    flagInclusion M.1.val u p ∈ tutteSideTrace M (.inr (triangleOf M u)) := by
  rw [P872.base_trace rfl]
  refine .inl ⟨p, ?_, rfl⟩
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · change u.1.1 ∈ M.2 at h; simpa [h] using hi
  · change ¬ u.1.1 ∈ M.2 at h; simpa [h] using hi

/-- Across a side of an inner flag one stays inside or stands on the rim. -/
theorem step {E : EmbeddedDisk M} (h : DiskGeometry E) {u : Flag n} (hu : Has E u) {p : Triangle} {i : Fin 3}
    (hi : barycentric p i = 0) : Has E (across M.1.val i u) ∨ flagInclusion M.1.val u p ∈ rim E := by
  rcases P84.side_cases M u i with rfl | ⟨he, -⟩ | ⟨he, -, hc⟩
  · obtain ⟨a, ha⟩ := hu
    exact .inl ⟨_, (h.flip a).trans (by rw [ha]; rfl)⟩
  · rw [he]; exact .inl (tri_has h (P70.triangleOf_seam M u).symm hu)
  · obtain ⟨c, hc1, -⟩ := base h hu
    have h1 := h.flip c
    by_cases hs : Slot E.filling.2 (diskFlip E.filling.2 c)
    · refine .inr (slot_rim hs ?_)
      rw [h1, trace_flip, hc1]
      exact mem_base_trace hi hc
    · left
      rw [hc1, P70.tutteFlip_triangleOf] at h1
      rw [he]
      exact tri_has h (P70.triangleOf_triangleFlag M _) (inner_base h h1 hs)

theorem point_tip {E : EmbeddedDisk M} (h : E.filling.1 = 0) (i : ℕ) : E.slotTrace i = {E.point} := by
  have h0 : ∀ i, boundaryDart E.filling.2 i = none := fun i => by
    cases hb : boundaryDart E.filling.2 i with
    | none => rfl
    | some a => exact absurd (pos_of_dart a) (by omega)
  simp [EmbeddedDisk.slotTrace, EmbeddedDisk.tip, h0]

theorem point_rim {E : EmbeddedDisk M} (h : E.filling.1 = 0) : E.point ∈ rim E :=
  mem_iUnion.2 ⟨0, by rw [point_tip h]; rfl⟩

/-- A point of the cell lies on the rim or in an inner flag. -/
theorem cell_cases {E : EmbeddedDisk M} (h : DiskGeometry E) {x} (hx : x ∈ E.cell) :
    x ∈ rim E ∨ ∃ u, Has E u ∧ x ∈ range (flagInclusion M.1.val u) := by
  rcases hx with (hx | hx) | ⟨h0, rfl⟩
  · obtain ⟨u, hu, hx⟩ := mem_iUnion₂.1 hx
    exact .inr ⟨u, ((good h).flags_iff u).1 hu, hx⟩
  · obtain ⟨a, hx⟩ := mem_iUnion.1 hx
    by_cases hs : Slot E.filling.2 a
    · exact .inl (slot_rim hs hx)
    · right
      cases hd : E.dart a with
      | inl u =>
        rw [hd] at hx
        obtain ⟨p, -, rfl⟩ := hx
        exact ⟨u, ⟨a, hd⟩, p, rfl⟩
      | inr q =>
        rw [hd] at hx
        obtain ⟨u, hu, hx⟩ := P872.trace_flags hx
        exact ⟨u, tri_has h ((P70.triangleOf_triangleFlag M q).trans hu.symm) (inner_base h hd hs), hx⟩
  · exact .inl (point_rim h0)

theorem rim_of_flag {E : EmbeddedDisk M} (h : DiskGeometry E) {t : Flag n} (ht : ¬ Has E t) :
    range (flagInclusion M.1.val t) ∩ E.cell ⊆ rim E := by
  rintro _ ⟨⟨p, rfl⟩, hx⟩
  rcases cell_cases h hx with hx | ⟨u, hu, r, hr⟩
  · exact hx
  · have key := P84.glue_lift M (Q := fun q => Has E q.1 ∨ flagInclusion M.1.val q.1 q.2 ∈ rim E)
      (fun u p i hi hq => by
        rcases hq with hq | hq
        · rcases step h hq hi with h1 | h1
          · exact .inl h1
          · right; change pt M _ p ∈ _; rw [glue_eq M u i hi]; exact h1
        · right; change pt M _ p ∈ _; rw [glue_eq M u i hi]; exact hq) (Quotient.exact hr)
    exact (key.mp (.inl hu)).resolve_left ht

/-- A side which is no inner dart meets the cell on the rim only. -/
theorem rim_of_side {E : EmbeddedDisk M} (h : DiskGeometry E) {s : TutteSide M}
    (hs : ∀ a, E.dart a = s → Slot E.filling.2 a) : tutteSideTrace M s ∩ E.cell ⊆ rim E := by
  rintro x ⟨hx, hc⟩
  cases s with
  | inl t =>
    obtain ⟨p, -, rfl⟩ := hx
    exact rim_of_flag h (fun ⟨a, ha⟩ => (hs a ha).uncrossed ((h.crossed a).2 ⟨t, ha⟩)) ⟨⟨p, rfl⟩, hc⟩
  | inr q =>
    obtain ⟨u, hu, hx⟩ := P872.trace_flags hx
    refine rim_of_flag h (fun hh => ?_) ⟨hx, hc⟩
    obtain ⟨c, hc, hn⟩ := base h hh
    exact hn (hs c (hc.trans (by rw [hu])))

theorem trace_cell (E : EmbeddedDisk M) (a) : tutteSideTrace M (E.dart a) ⊆ E.cell :=
  fun _ hx => .inl (.inr (mem_iUnion.2 ⟨a, hx⟩))

theorem flag_cell {E : EmbeddedDisk M} {t} (h : t ∈ E.flags) : range (flagInclusion M.1.val t) ⊆ E.cell :=
  fun _ hx => .inl (.inl (mem_iUnion₂.2 ⟨t, h, hx⟩))

theorem slotTrace_cell (E : EmbeddedDisk M) (i : ℕ) : E.slotTrace i ⊆ E.cell := by
  rcases Nat.eq_zero_or_pos E.filling.1 with h | h
  · rw [point_tip h]; rintro _ rfl; exact .inr ⟨h, rfl⟩
  · obtain ⟨a, ha⟩ := bd_exists E.filling.2 h i
    rw [slotTrace_some ha]; exact trace_cell E a

end CriticalFK.P1487
