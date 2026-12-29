import CriticalFK.P490Disk
import CriticalFK.P505Incidence
import CriticalFK.I01DefsRingPanels

/-! P874: the original flags of a disk are covered by the two pieces of a
peeling step and its exposed ring. Only crossed darts are followed. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P874
open I01 S03

section one
variable {n : ℕ+} {M : ST1.Decorated n}

/-- Crossed darts are exactly flags, and rotation at a crossed dart is the original one. -/
def Good (D : EmbeddedDisk M) : Prop :=
  (∀ a, diskCrossed D.filling.2 a ↔ ∃ t, D.dart a = .inl t) ∧
  ∀ a, diskCrossed D.filling.2 a → D.dart (diskNext D.filling.2 a) = tutteNext M (D.dart a)

/-- The flag `t` is a dart of the disk. -/
def Has (D : EmbeddedDisk M) (t : ST1.Flag n) : Prop := ∃ a, D.dart a = .inl t

theorem next_triangle {t u : ST1.Flag n} (h : tutteNext M (.inl u) = .inl t) :
    triangleOf M t = triangleOf M u := by
  unfold tutteNext at h
  simp only at h
  split_ifs at h with hu
  cases h
  refine (Quotient.sound ?_).symm
  exact Relation.EqvGen.rel u (seam M u) rfl

theorem boundary_uncrossed {p : ℕ} {D : Disk p} {i : ℕ} {a : DiskDart D}
    (h : boundaryDart D i = some a) : ¬ diskCrossed D a :=
  P490.Slot.uncrossed ⟨i, h⟩

theorem Good.flag_mem {D : EmbeddedDisk M} (hD : Good D) {t : ST1.Flag n} (h : Has D t) :
    t ∈ D.flags := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun i _ hb => boundary_uncrossed hb ((hD.1 a).2 ⟨t, ha⟩), t, ha, rfl⟩

theorem Good.range_subset {D : EmbeddedDisk M} (hD : Good D) {t : ST1.Flag n} (h : Has D t) :
    range (ST1.flagInclusion M.1.val t) ⊆ D.cell :=
  fun _ hp => Or.inl (Or.inl (mem_iUnion₂.mpr ⟨t, hD.flag_mem h, hp⟩))

theorem bridge_step {z : PeelState M} {D E : EmbeddedDisk M} (hz : Good z.disk)
    (h : EmbeddedBridge z D E) :
    Good D ∧ Good E ∧ ∀ t, Has z.disk t → Has D t ∨ Has E t := by
  obtain ⟨e, ⟨-, hn, hc, -⟩, hD, hE, -⟩ := h
  refine ⟨⟨fun a => ?_, fun a ha => ?_⟩, ⟨fun a => ?_, fun a ha => ?_⟩, ?_⟩
  · rw [hD a]; exact (hc (.inl (.inl a))).trans (hz.1 _)
  · have h1 : bridgeNext D.filling.2 E.filling.2 (.inl (.inl a)) =
        .inl (.inl (diskNext D.filling.2 a)) := if_neg fun hb => boundary_uncrossed hb ha
    rw [hD, hD, ← h1, hn]
    exact hz.2 _ ((hc (.inl (.inl a))).1 ha)
  · rw [hE a]; exact (hc (.inl (.inr a))).trans (hz.1 _)
  · have h1 : bridgeNext D.filling.2 E.filling.2 (.inl (.inr a)) =
        .inl (.inr (diskNext E.filling.2 a)) := if_neg fun hb => boundary_uncrossed hb ha
    rw [hE, hE, ← h1, hn]
    exact hz.2 _ ((hc (.inl (.inr a))).1 ha)
  · rintro t ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := e.surjective a
    rcases b with (d | d) | b
    · exact Or.inl ⟨d, (hD d).trans ha⟩
    · exact Or.inr ⟨d, (hE d).trans ha⟩
    · exact ((hc (.inr b)).2 ((hz.1 _).2 ⟨t, ha⟩)).elim

theorem faceBase_uncrossed {p q : ℕ} {D : Disk p} {E : Disk q} {w : List Bool}
    {i : Fin w.length} {a : (DiskDart D ⊕ DiskDart E) ⊕ Bool}
    (h : faceBase D E w i = some (.inl a)) : ¬ bridgeCrossed D E a := by
  unfold faceBase at h
  simp only at h
  split_ifs at h
  · cases h; exact id
  · obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.1 h
    cases he; exact boundary_uncrossed hb
  · obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.1 h
    cases he; exact boundary_uncrossed hb
end one

theorem face_step {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)}
    {s : F14.Side} {runs : List ℕ} {D E : EmbeddedDisk (ST1.representative x.1.1)}
    (hz : Good z.disk) {e} (h : FacePanelIdentification x z s runs D E e) :
    Good D ∧ Good E ∧ ∀ t, Has z.disk t → Has D t ∨ Has E t ∨
      ∃ i u, z.disk.dart (e (.inr (i, (runWord s runs)[i]))) = .inl u ∧
        triangleOf (ST1.representative x.1.1) t = triangleOf (ST1.representative x.1.1) u := by
  obtain ⟨⟨-, hn, hc, -⟩, hD, hE⟩ := h
  refine ⟨⟨fun a => ?_, fun a ha => ?_⟩, ⟨fun a => ?_, fun a ha => ?_⟩, ?_⟩
  · rw [hD a]; exact (hc (.inl (.inl (.inl a)))).trans (hz.1 _)
  · have h1 : faceNext D.filling.2 E.filling.2 (runWord s runs) (.inl (.inl (.inl a))) =
        .inl (.inl (.inl (diskNext D.filling.2 a))) :=
      dif_neg fun ⟨i, hi⟩ => faceBase_uncrossed hi ha
    rw [hD, hD, ← h1, hn]
    exact hz.2 _ ((hc (.inl (.inl (.inl a)))).1 ha)
  · rw [hE a]; exact (hc (.inl (.inl (.inr a)))).trans (hz.1 _)
  · have h1 : faceNext D.filling.2 E.filling.2 (runWord s runs) (.inl (.inl (.inr a))) =
        .inl (.inl (.inr (diskNext E.filling.2 a))) :=
      (dif_neg fun ⟨i, hi⟩ => faceBase_uncrossed hi ha).trans
        (if_neg fun hb => boundary_uncrossed hb ha)
    rw [hE, hE, ← h1, hn]
    exact hz.2 _ ((hc (.inl (.inl (.inr a)))).1 ha)
  · rintro t ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := e.surjective a
    rcases b with ((d | d) | b) | ⟨i, b⟩
    · exact Or.inl ⟨d, (hD d).trans ha⟩
    · exact Or.inr (Or.inl ⟨d, (hE d).trans ha⟩)
    · exact ((hc (.inl (.inr b))).2 ((hz.1 _).2 ⟨t, ha⟩)).elim
    · right; right
      by_cases hb : b = (runWord s runs)[i]
      · exact ⟨i, t, hb ▸ ha, rfl⟩
      · have hb' : b = !(runWord s runs)[i] := by
          revert hb; cases b <;> cases (runWord s runs)[i] <;> simp
        have hx : diskCrossed z.disk.filling.2 (e (.inr (i, (runWord s runs)[i]))) :=
          (hc (.inr (i, (runWord s runs)[i]))).1 trivial
        obtain ⟨u, hu⟩ := (hz.1 _).1 hx
        refine ⟨i, u, hu, next_triangle ?_⟩
        rw [← hu, ← hz.2 _ hx, ← hn]
        have h1 : faceNext D.filling.2 E.filling.2 (runWord s runs)
            (.inr (i, (runWord s runs)[i])) = .inr (i, !(runWord s runs)[i]) := if_pos rfl
        rw [h1, ← hb', ha]

end CriticalFK.P874
