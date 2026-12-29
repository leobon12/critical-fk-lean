import CriticalFK.P874Ring
import CriticalFK.P874Cell
import CriticalFK.P656Boundary

/-! P874: one peeling step splits the darts of a disk into the child, the
survivor and the exposed operation; the active slot belongs to neither disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P874
open I01 S03

section one
variable {n : ℕ+} {M : ST1.Decorated n}

theorem active_boundary {z : PeelState M} (hz : z.Valid) : z.frame.active ∈ z.disk.boundary := by
  obtain ⟨-, -, i, hi⟩ := hz
  have h : z.frame.active ∈ z.frame.slots.reverse := by simp [S08.SlotFrame.slots]
  rw [hi] at h
  exact List.mem_rotate.mp h

theorem valid_pos {z : PeelState M} (hz : z.Valid) : 0 < z.disk.filling.1 := by
  rw [← P656.boundary_length]
  exact List.length_pos_of_mem (active_boundary hz)

/-- A whole flag inside of a slice of a ring is one of its flags. -/
theorem slice_flag {r : RingPanel M} {lo hi : ℕ} {t : ST1.Flag n}
    (h : ST1.flagInclusion M.1.val t centre ∈ r.slice lo hi) :
    ∃ i u, r.flag i = some u ∧ triangleOf M t = triangleOf M u := by
  obtain ⟨t', ⟨i, -, -, u, hu, ht⟩, q, hq⟩ := mem_iUnion₂.mp h
  obtain rfl := (centre_flag hq.symm).2
  exact ⟨i, u, hu, ht⟩

theorem crossed_some {s : TutteSide M} {u : ST1.Flag n} (h : crossedFlag s = some u) :
    s = .inl u := by
  cases s with
  | inl t => cases h; rfl
  | inr q => cases h

theorem edge_centre {z : PeelState M} {t : ST1.Flag n} :
    ST1.flagInclusion M.1.val t centre ∉ activeEdgeTrace z := by
  intro h
  obtain ⟨a, h⟩ := mem_iUnion.mp h
  obtain ⟨-, h⟩ := mem_iUnion.mp h
  exact trace_centre h

theorem seam_flag {s : TutteSide M} {u t : ST1.Flag n} (h : tutteNext M (.inl u) = s)
    (hs : ∃ v, s = .inl v) (ht : t = seam M u) : s = .inl t := by
  obtain ⟨v, rfl⟩ := hs
  rw [ht, next_flag h]
end one

/-- What a step does to the darts. -/
structure Split {n : ℕ+} {M : ST1.Decorated n} (z : PeelState M) (C E : EmbeddedDisk M)
    (X : Set (ST1.FlagSphere M.1.val)) : Prop where
  child : range C.dart ⊆ range z.disk.dart
  after : range E.dart ⊆ range z.disk.dart
  disj : Disjoint (range C.dart) (range E.dart)
  slot : ∀ d ∈ range C.dart ∪ range E.dart, sideNumber d ≠ z.frame.active
  ring : ∀ t, ST1.flagInclusion M.1.val t centre ∈ X →
    (.inl t : TutteSide M) ∈ range z.disk.dart \ (range C.dart ∪ range E.dart)

variable {k : ℕ} {x : FiniteSample k}

theorem bridge_split {z : PeelState (ST1.representative x.1.1)} {D E} (hz : z.Valid)
    (h : EmbeddedBridge z D E) : Split z D E (activeEdgeTrace z) := by
  obtain ⟨e, ⟨-, -, -, hr⟩, hD, hE, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_, fun t ht => (edge_centre ht).elim⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨_, (hD a).symm⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨_, (hE a).symm⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    rw [hD, hE] at hb
    simpa using e.injective (hz.1 hb)
  · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) h
    · rw [hD, ← hr] at h
      simpa using e.injective (hz.1 (P656.sideNumber_injective h))
    · rw [hE, ← hr] at h
      simpa using e.injective (hz.1 (P656.sideNumber_injective h))

theorem Split.symm {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} {C E X}
    (h : Split z C E X) : Split z E C X :=
  ⟨h.after, h.child, h.disj.symm, by rw [union_comm]; exact h.slot,
    by rw [union_comm]; exact h.ring⟩

theorem panel_flag {z : PeelState (ST1.representative x.1.1)}
    {a : PeelEvent (ST1.representative x.1.1)} {s : F14.Side} {runs : List ℕ}
    (hs : a.step = .face s runs)
    (hex : ∃ e, FacePanelIdentification x z s runs a.child a.after.disk e) {i u}
    (hu : (facePanel x z a).flag i = some u) :
    ∃ i, z.disk.dart (hex.choose (.inr (i, (runWord s runs)[i]))) = .inl u := by
  have hp : ∀ r : RingPanel (ST1.representative x.1.1), r = facePanel x z a →
      ∀ i, r.flag i = some u →
        ∃ i, z.disk.dart (hex.choose (.inr (i, (runWord s runs)[i]))) = .inl u := by
    intro r hr
    rcases a with ⟨st, ins, C, E⟩
    dsimp only at hs
    subst hs
    simp only [facePanel, dif_pos hex] at hr
    subst hr
    exact fun i hi => ⟨i, crossed_some hi⟩
  exact hp _ rfl i hu

theorem face_split {z : PeelState (ST1.representative x.1.1)} {a} (hz : z.Valid)
    (hg : Good z.disk) {s : F14.Side} {runs : List ℕ} (hs : a.step = .face s runs)
    (hex : ∃ e, FacePanelIdentification x z s runs a.child a.after.disk e) :
    Split z a.child a.after.disk (exposedOperation x z a) := by
  obtain ⟨⟨-, hn, hc, hr⟩, hD, hE⟩ := hex.choose_spec
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨_, (hD a).symm⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨_, (hE a).symm⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    rw [hD, hE] at hb
    simpa using hex.choose.injective (hz.1 hb)
  · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) h
    · rw [hD, ← hr] at h
      simpa using hex.choose.injective (hz.1 (P656.sideNumber_injective h))
    · rw [hE, ← hr] at h
      simpa using hex.choose.injective (hz.1 (P656.sideNumber_injective h))
  · intro t ht
    have key : ∃ i b, z.disk.dart (hex.choose (.inr (i,b))) = .inl t := by
      unfold exposedOperation at ht
      rw [hs] at ht
      rcases ht with ht | ht
      · obtain ⟨i, u, hu, htu⟩ := slice_flag ht
        obtain ⟨i, hi⟩ := panel_flag hs hex hu
        have hx := (hc (.inr (i, (runWord s runs)[i]))).1 trivial
        rcases triangle_flags htu.symm with rfl | h
        · exact ⟨i, _, hi⟩
        · refine ⟨i, !(runWord s runs)[i], ?_⟩
          have h1 : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs)
              (.inr (i, (runWord s runs)[i])) = .inr (i, !(runWord s runs)[i]) := if_pos rfl
          rw [← h1, hn]
          have h2 := hg.2 _ hx
          refine seam_flag (by rw [h2, hi]) ?_ h
          refine (hg.1 _).1 ?_
          rw [← hn, h1]
          exact (hc (.inr (i, !(runWord s runs)[i]))).1 trivial
      · exact (edge_centre ht).elim
    obtain ⟨i, b, hb⟩ := key
    refine ⟨⟨_, hb⟩, ?_⟩
    rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · rw [hD, ← hb] at ha
      simpa using hex.choose.injective (hz.1 ha)
    · rw [hE, ← hb] at ha
      simpa using hex.choose.injective (hz.1 ha)

theorem event_split {z : PeelState (ST1.representative x.1.1)} {a} (hg : Good z.disk)
    (h : IsPeelEvent x z a) : Split z a.child a.after.disk (exposedOperation x z a) := by
  obtain ⟨hz, -, -, -, h⟩ := h
  rcases a with ⟨st, ins, C, E⟩
  rcases st with ⟨s, j⟩ | ⟨s, runs⟩ <;> cases ins <;> try contradiction
  · obtain ⟨-, -, -, hB, -⟩ := h
    split_ifs at hB with hs
    · exact bridge_split hz hB
    · exact (bridge_split hz hB).symm
  · obtain ⟨-, -, hF, -⟩ := h
    obtain ⟨-, -, -, e, hA, hD, hE, -⟩ := hF
    exact face_split hz hg rfl ⟨e, hA, hD, hE⟩

end CriticalFK.P874
