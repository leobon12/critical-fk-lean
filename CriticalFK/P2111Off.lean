import CriticalFK.P1587Ring
import CriticalFK.P1587Entry
import CriticalFK.P1761Nested
import CriticalFK.P865Nest

/-! P2111, part 1 (one finite map): the disk of a step has no point in the inner part of a ringed disk which has other darts. Also for a point disk: its point is the origin of a dart which the step takes off, and if the flag of this dart
lay in the ringed disk, then the dart itself would (`Ringed.base`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2111
open I01 S03 S08 S48 ST1 P1587

variable {n : ℕ+} {M : Decorated n}

/-- The flag u has the dart d on a side. -/
def Has (M : Decorated n) (d : TutteSide M) (u : Flag n) : Prop := d = .inl u ∨ d = .inr (triangleOf M u)

theorem not_in {m : EmbeddedDisk M} {L} (H : Ringed m L) {d : TutteSide M} (hd : d ∉ range m.dart) {u : Flag n} (hu : Has M d u) : ¬ InD m u := by
  intro h
  rcases hu with rfl | rfl
  · obtain ⟨a, ha⟩ := h
    exact hd ⟨a, ha⟩
  · obtain ⟨c, hc⟩ := H.base h
    exact hd ⟨c, hc⟩

theorem has_flag (q : TutteTriangle M) : Has M (.inr q) (triangleFlag M q) := .inr (by rw [P70.triangleOf_triangleFlag])
theorem has_seam (q : TutteTriangle M) : Has M (.inr q) (seam M (triangleFlag M q)) := .inr (by rw [P70.triangleOf_seam, P70.triangleOf_triangleFlag])

theorem trace_flag {d : TutteSide M} {y} (hy : y ∈ tutteSideTrace M d) : ∃ u, Has M d u ∧ y ∈ range (flagInclusion M.1.val u) := by
  cases d with
  | inl u =>
    obtain ⟨p, -, rfl⟩ := hy
    exact ⟨u, .inl rfl, p, rfl⟩
  | inr q =>
    rcases hy with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩
    · exact ⟨_, has_flag q, p, rfl⟩
    · exact ⟨_, has_seam q, p, rfl⟩

theorem origin_flag (d : TutteSide M) : ∃ u, Has M d u ∧ sideOrigin M d ∈ range (flagInclusion M.1.val u) := by
  cases d with
  | inl u => exact ⟨u, .inl rfl, _, rfl⟩
  | inr q => exact ⟨_, has_seam q, _, rfl⟩

/-- Every point of D lies in a flag which is not in m. -/
def Off (m D : EmbeddedDisk M) : Prop := ∀ y ∈ D.cell, ∃ u, ¬ InD m u ∧ y ∈ range (flagInclusion M.1.val u)

theorem off_of {m D : EmbeddedDisk M} {L} (H : Ringed m L) (hd : Disjoint (range D.dart) (range m.dart))
    (hp : D.filling.1 = 0 → ∃ d u, d ∉ range m.dart ∧ Has M d u ∧ D.point ∈ range (flagInclusion M.1.val u)) : Off m D := by
  intro y hy
  have out : ∀ a, D.dart a ∉ range m.dart := fun a h => disjoint_left.1 hd ⟨a, rfl⟩ h
  rcases hy with (hy | hy) | ⟨h0, rfl⟩
  · obtain ⟨t, ⟨a, -, u, hu, ht⟩, hy⟩ := mem_iUnion₂.1 hy
    refine ⟨t, fun h => ?_, hy⟩
    have h1 : InD m u := by
      rcases (P70.triangleOf_eq_iff M u t).1 ht with rfl | rfl
      · exact h
      · have := H.seam_in h
        rwa [show seam M (seam M u) = u by simpa using P70.seam_involutive M u] at this
    obtain ⟨c, hc⟩ := h1
    exact out a ⟨c, hc.trans hu.symm⟩
  · obtain ⟨a, hy⟩ := mem_iUnion.1 hy
    obtain ⟨u, h1, h2⟩ := trace_flag hy
    exact ⟨u, not_in H (out a) h1, h2⟩
  · obtain ⟨d, u, h1, h2, h3⟩ := hp h0
    exact ⟨u, not_in H h1 h2, h3⟩

/-- The point of a point disk is the origin of a dart which the step takes off. -/
theorem step_point {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} (hz : IsPeelEvent x z e) (h0 : e.child.filling.1 = 0) :
    ∃ d u, d ∈ range z.disk.dart ∧ d ∉ range e.after.disk.dart ∧ Has (ST1.representative x.1.1) d u ∧
      e.child.point ∈ range (flagInclusion (ST1.representative x.1.1).1.val u) := by
  obtain ⟨hv, -, -, -, h⟩ := hz
  have hi := hv.1
  cases hs : e.step with
  | bridge s j =>
    cases ha : e.instruction with
    | face => rw [hs, ha] at h; exact h.elim
    | bridge s' j' paired =>
      rw [hs, ha] at h
      obtain ⟨-, -, -, h, -⟩ := h
      split_ifs at h with hl
      · obtain ⟨E, -, -, h2, -, -, h3, -⟩ := h
        obtain ⟨u, h4, h5⟩ := origin_flag (z.disk.dart (E (.inr true)))
        refine ⟨_, u, ⟨_, rfl⟩, ?_, h4, by rw [h3 h0]; exact h5⟩
        rintro ⟨a, ha⟩
        have := E.injective (hi ((h2 a).symm.trans ha))
        simp at this
      · obtain ⟨E, -, h2, -, -, -, -, h3⟩ := h
        obtain ⟨u, h4, h5⟩ := origin_flag (z.disk.dart (E (.inr false)))
        refine ⟨_, u, ⟨_, rfl⟩, ?_, h4, by rw [h3 h0]; exact h5⟩
        rintro ⟨a, ha⟩
        have := E.injective (hi ((h2 a).symm.trans ha))
        simp at this
  | face s runs =>
    cases ha : e.instruction with
    | bridge => rw [hs, ha] at h; exact h.elim
    | face s' degree r c =>
      rw [hs, ha] at h
      obtain ⟨-, -, ⟨-, -, -, E, -, -, h2, -, -, i, t, h3, -, h4⟩, -⟩ := h
      refine ⟨_, t, ⟨_, rfl⟩, ?_, .inl h3, by rw [h4 h0]; exact ⟨_, rfl⟩⟩
      rintro ⟨a, ha⟩
      have := E.injective (hi ((h2 a).symm.trans ha))
      simp at this

/-- Two steps of one caller: the disk of the first is off every ringed part of the disk of the second. -/
theorem off_steps {x : PalmSample} {a : S12.Address} {c} (hc : mosaicCaller x a = some c) {i l : ℕ} {e e' : PeelEvent (ST1.representative x.2.1.1.1)}
    (he : (mosaicTrace x a)[i]? = some e) (he' : (mosaicTrace x a)[l]? = some e') (hil : i ≠ l) {m : EmbeddedDisk (ST1.representative x.2.1.1.1)} {L} (H : Ringed m L)
    (hm : range m.dart ⊆ range e'.child.dart) : Off m e.child := by
  have h1 := P872.at_disj hc hil
  have hml := hm.trans (P872.child_at hc he')
  refine off_of H (h1.mono (P872.child_at hc he) hml) fun h0 => ?_
  obtain ⟨z, hz, hv, -⟩ := P872.step_data hc he
  obtain ⟨d, u, h2, h3, h4, h5⟩ := step_point hv h0
  exact ⟨d, u, fun h => disjoint_left.1 h1 ⟨z, e, hz, he, h2, h3⟩ (hml h), h4, h5⟩

end CriticalFK.P2111
