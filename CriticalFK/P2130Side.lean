import CriticalFK.P2138
import CriticalFK.P1343Chunk

/-! P2130: which triangles a disk, a step, a sweep owns. A triangle belongs to a disk if a crossed side of it is a dart of the disk. The base of a triangle
which belongs to a disk is a dart of the disk, but no slot of its boundary; a base which is a dart and no slot belongs to a triangle of the disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2130
open I01 S03 P1856 P872 P2138

section disk
variable {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M}

/-- The triangle T belongs to the disk. -/
def In (D : EmbeddedDisk M) (T : TutteTriangle M) : Prop := ∃ v, triangleOf M v = T ∧ (.inl v : TutteSide M) ∈ range D.dart

theorem next_cases (v : ST1.Flag n) : tutteNext M (.inl v) = .inl (seam M v) ∨ tutteNext M (.inl v) = .inr (triangleOf M v) := by
  simp only [tutteNext]; split_ifs
  · exact .inl rfl
  · exact .inr rfl

/-- The three darts of a triangle of a disk. -/
theorem in_darts (hD : Exact D) {v : ST1.Flag n} (hv : (.inl v : TutteSide M) ∈ range D.dart) :
    (.inl (seam M v) : TutteSide M) ∈ range D.dart ∧ ∃ d, ¬ P490.Slot D.filling.2 d ∧ D.dart d = .inr (triangleOf M v) := by
  obtain ⟨a, ha⟩ := hv
  have hc : diskCrossed D.filling.2 a := (hD.2.1 a).2 ⟨v, ha⟩
  have hs : ¬ P490.Slot D.filling.2 a := fun h => h.uncrossed hc
  obtain ⟨h3, h | h | h⟩ := P490.triangle hs
  · obtain ⟨-, h1, h2⟩ := h
    obtain ⟨w, hw⟩ := (hD.2.1 _).1 h1
    have e1 := hD.2.2 a hc
    rw [ha, hw] at e1
    obtain rfl := P874.next_flag e1.symm
    refine ⟨⟨_, hw⟩, _, fun h => h.next.uncrossed (by rw [h3]; exact hc), ?_⟩
    have e2 := hD.2.2 _ h1
    rw [hw] at e2
    rcases next_cases (M := M) (seam M v) with e3 | e3
    · exact absurd ((hD.2.1 _).2 ⟨_, e2.trans e3⟩) h2
    · rw [e2, e3, P872.triangle_seam]
  · obtain ⟨-, h1, h2⟩ := h
    have e1 := hD.2.2 a hc
    rw [ha] at e1
    have e2 : D.dart (diskNext D.filling.2 a) = .inr (triangleOf M v) := by
      rcases next_cases (M := M) v with e3 | e3
      · exact absurd ((hD.2.1 _).2 ⟨_, e1.trans e3⟩) h1
      · exact e1.trans e3
    obtain ⟨w, hw⟩ := (hD.2.1 _).1 h2
    have e4 := hD.2.2 _ h2
    rw [h3, ha, hw] at e4
    obtain rfl := P874.next_flag e4.symm
    refine ⟨⟨_, by rw [hw, P70.seam_involutive M w]⟩, _, fun h => h.next.uncrossed h2, e2⟩
  · exact absurd hc h.1

theorem in_all (hD : Exact D) {T : TutteTriangle M} (h : In D T) (v) (hv : triangleOf M v = T) : (.inl v : TutteSide M) ∈ range D.dart := by
  obtain ⟨w, hw, h⟩ := h
  rcases triangle_pair (hw.trans hv.symm) with rfl | rfl
  · exact h
  · exact (in_darts hD h).1

theorem in_base (hD : Exact D) {T : TutteTriangle M} (h : In D T) : ∃ d, ¬ P490.Slot D.filling.2 d ∧ D.dart d = .inr T := by
  obtain ⟨w, rfl, h⟩ := h
  exact (in_darts hD h).2

theorem in_off (hD : Exact D) (hi : Function.Injective D.dart) {T : TutteTriangle M} (h : In D T) : sideNumber (.inr T : TutteSide M) ∉ D.boundary := by
  obtain ⟨d, hd, e⟩ := in_base hD h
  intro h'
  obtain ⟨r, hr, e'⟩ := P1312.mem_boundary.1 h'
  have := hi ((P656.sideNumber_injective e').trans e.symm)
  exact hd (this ▸ hr)

/-- A base which is a dart of the disk. -/
theorem base_in (hD : Exact D) {T : TutteTriangle M} (h : (.inr T : TutteSide M) ∈ range D.dart) : sideNumber (.inr T : TutteSide M) ∈ D.boundary ∨ In D T := by
  obtain ⟨d, hd⟩ := h
  by_cases hs : P490.Slot D.filling.2 d
  · exact .inl (P1312.mem_boundary.2 ⟨d, hs, by rw [hd]⟩)
  · right
    obtain ⟨h3, h | h | h⟩ := P490.triangle hs
    · obtain ⟨t, ht⟩ := (hD.2.1 _).1 h.1; rw [hd] at ht; cases ht
    · obtain ⟨t, ht⟩ := (hD.2.1 _).1 h.1; rw [hd] at ht; cases ht
    · obtain ⟨w, hw⟩ := (hD.2.1 _).1 h.2.2
      have e := hD.2.2 _ h.2.2
      rw [h3, hd, hw] at e
      rcases next_cases (M := M) w with e3 | e3
      · rw [e3] at e; cases e
      · rw [e3] at e; exact ⟨w, (Sum.inr.inj e).symm, _, hw⟩

theorem flip_mem (hD : Exact D) {s : TutteSide M} (h : s ∈ range D.dart) : tutteFlip M s ∈ range D.dart := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, hD.1 a⟩

/-- Two triangles with a common side. -/
def Meet (T V : TutteTriangle M) : Prop := tutteFlip M (.inr T) = .inr V ∨ ∃ v w, triangleOf M v = T ∧ triangleOf M w = V ∧ tutteFlip M (.inl v) = .inl w

/-- **Triangles over one side of a disk.** -/
theorem meet_in (hD : Exact D) {T V : TutteTriangle M} (hm : Meet T V) (h : In D T) :
    In D V ∨ (tutteFlip M (.inr T) = .inr V ∧ sideNumber (.inr V : TutteSide M) ∈ D.boundary) := by
  rcases hm with hm | ⟨v, w, hv, hw, hm⟩
  · obtain ⟨d, -, hd⟩ := in_base hD h
    have := flip_mem hD ⟨d, hd⟩
    rw [hm] at this
    exact (base_in hD this).symm.imp id fun h => ⟨hm, h⟩
  · have := flip_mem hD (in_all hD h v hv)
    rw [hm] at this
    exact .inl ⟨w, hw, this⟩
end disk

/-! ### One step -/
section step
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}

/-- The triangle T lies on the ring of the step. -/
def Ringed (x : FiniteSample k) (z : PeelState (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1)) (T : TutteTriangle (ST1.representative x.1.1)) : Prop :=
  ∃ s runs, e.step = .face s runs ∧ ∃ v, triangleOf _ v = T ∧ (.inl v : TutteSide _) ∈ (facePanel x z e).sides 0 (facePanel x z e).outer

theorem side_flag {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {lo hi : ℕ} {v} : (.inl v : TutteSide M) ∈ r.sides lo hi ↔
    ∃ i, lo ≤ r.baseIndex i ∧ r.baseIndex i < hi ∧ r.flag i = some v := by
  unfold RingPanel.sides
  simp only [List.mem_map, Sum.inl.injEq, exists_eq_right, List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, and_assoc]

/-- Every triangle goes to the child, to the ring or to the survivor. -/
theorem step_cover (hz : Exact z.disk) (h : IsPeelEvent x z e) {T} (hT : In z.disk T) : In e.child T ∨ Ringed x z e T ∨ In e.after.disk T := by
  obtain ⟨v, hv, d, hd⟩ := hT
  have hc : diskCrossed z.disk.filling.2 d := (hz.2.1 d).2 ⟨v, hd⟩
  cases hs : e.step with
  | bridge s j =>
    have key : ∀ {D E : EmbeddedDisk (ST1.representative x.1.1)}, EmbeddedBridge z D E → In D T ∨ In E T := by
      rintro D E ⟨g, ⟨-, -, hx, -⟩, hD, hE, -⟩
      obtain ⟨b, rfl⟩ := g.surjective d
      rcases b with (b | b) | b
      · exact .inl ⟨v, hv, b, (hD b).trans hd⟩
      · exact .inr ⟨v, hv, b, (hE b).trans hd⟩
      · exact ((hx _).2 hc).elim
    obtain ⟨-, -, -, -, h⟩ := h
    rw [hs] at h
    cases hi : e.instruction with
    | face _ _ _ _ => rw [hi] at h; exact h.elim
    | bridge _ _ _ =>
      rw [hi] at h
      obtain ⟨-, -, -, h, -⟩ := h
      split_ifs at h
      · exact (key h).imp id .inr
      · exact (key h).symm.imp id .inr
  | face s runs =>
    obtain ⟨-, -, -, e₀, q1, q2, q3, -⟩ := P1343.event_face h hs
    have hex : ∃ g, FacePanelIdentification x z s runs e.child e.after.disk g := ⟨e₀, q1, q2, q3⟩
    obtain ⟨⟨-, hn, hx, -⟩, hD, hE⟩ := hex.choose_spec
    obtain ⟨b, rfl⟩ := hex.choose.surjective d
    rcases b with ((b | b) | b) | ⟨i, b⟩
    · exact .inl ⟨v, hv, b, (hD b).trans hd⟩
    · exact .inr (.inr ⟨v, hv, b, (hE b).trans hd⟩)
    · exact ((hx _).2 hc).elim
    · refine .inr (.inl ⟨s, runs, hs, ?_⟩)
      -- the side of the letter
      obtain ⟨u, hu⟩ := (hz.2.1 _).1 ((hx (.inr (i, (runWord s runs)[i]))).1 trivial)
      have hut : triangleOf _ u = T := by
        by_cases hb : b = (runWord s runs)[i]
        · subst hb; rw [hu] at hd; rw [Sum.inl.inj hd]; exact hv
        · have hb' : b = !(runWord s runs)[i] := by revert hb; cases b <;> cases (runWord s runs)[i] <;> simp
          have h1 : faceNext e.child.filling.2 e.after.disk.filling.2 (runWord s runs) (.inr (i, (runWord s runs)[i])) = .inr (i, !(runWord s runs)[i]) := ite_eq_left rfl
          have h2 := hz.2.2 _ ((hx (.inr (i, (runWord s runs)[i]))).1 trivial)
          rw [← hn, h1, ← hb', hd, hu] at h2
          rw [← hv, P874.next_flag h2.symm, P872.triangle_seam]
      refine ⟨u, hut, side_flag.2 ?_⟩
      have hF : ∃ i, (facePanel x z e).flag i = some u := by
        have hF : facePanel x z e = ⟨(runWord s runs).length, runs.length,
            (fun i => let j := ((runWord s runs).take (i.val+1)).count true - 1
              if s = .left then j else runs.length-1-j),
            (fun i => crossedFlag (z.disk.dart (hex.choose (.inr (i,(runWord s runs)[i]))))),
            (fun i => (faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i).map
              (fun b => sideNumber (z.disk.dart (hex.choose b)))),
            (fun i => (runWord s runs)[i])⟩ := by
          unfold facePanel; rw [hs]; exact dite_eq_left hex
        rw [hF]
        exact ⟨i, by dsimp only; rw [hu]; rfl⟩
      obtain ⟨i', hi'⟩ := hF
      exact ⟨i', Nat.zero_le _, P872.panel_bound hs i', hi'⟩
end step

/-! ### One piece -/
section piece
variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x} {j : ℕ} {a : S12.Address} {t u : MosaicTime}

/-- The triangle T stands at a side of the piece. -/
def Own (p : MosaicPiece x) (T : TutteTriangle (ST1.representative x.2.1.1.1)) : Prop := ∃ v, triangleOf _ v = T ∧ (.inl v : TutteSide _) ∈ rawSides p

theorem own_sweep (hr : p.request = .sweep a t u) (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) {T} :
    Own p T ↔ ∃ i z e, Step p a i z e ∧ (In e.child T ∨ Ringed x.2.1 z e T) := by
  unfold Own
  simp only [rawSides, hr]
  constructor
  · rintro ⟨v, hv, hm⟩
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
    obtain ⟨i, z, e, l, H, h1, -⟩ := (sweep_get hr hp _ _).1 hn
    refine ⟨i, z, e, H, ?_⟩
    rcases (step_get H _ _).1 h1 with ⟨-, h5 | ⟨s, runs, hs, h5⟩, -⟩ | ⟨l', -, h5⟩
    · exact absurd h5 (active_base (P874.active_boundary H.valid.1) H.exact)
    · exact .inr ⟨s, runs, hs, v, hv, h5⟩
    · exact .inl ⟨v, hv, mem_sides.1 (List.mem_of_getElem? h5)⟩
  · rintro ⟨i, z, e, H, ⟨v, hv, h5⟩ | ⟨s, runs, hs, v, hv, h5⟩⟩
    · obtain ⟨n', hn'⟩ := List.getElem?_of_mem (mem_sides.2 h5)
      exact ⟨v, hv, List.mem_of_getElem? (child_place hr hp H.event hn')⟩
    · refine ⟨v, hv, ?_⟩
      have h6 : (.inl v : TutteSide _) ∈ P2046.stepSides (some z) e (facePanel x.2.1) := by
        unfold P2046.stepSides; simp only [hs]
        exact List.mem_append_left _ (List.mem_append_right _ h5)
      obtain ⟨l, hl⟩ := List.getElem?_of_mem h6
      exact List.mem_of_getElem? ((sweep_get hr hp _ _).2 ⟨i, z, e, l, H, hl, rfl⟩)

/-- A triangle of a step is taken off by this step. -/
theorem step_at {i z e} (H : Step p a i z e) {T} (hT : In e.child T ∨ Ringed x.2.1 z e T) : ∃ v, triangleOf _ v = T ∧ (.inl v : TutteSide _) ∈ At x a (p.first + i) := by
  obtain ⟨c, hc⟩ := P1118.caller_of_trace H.trace
  rcases hT with ⟨v, hv, h5⟩ | ⟨s, runs, hs, v, hv, h5⟩
  · exact ⟨v, hv, child_at hc H.trace h5⟩
  · exact ⟨v, hv, (exposed_at hc H.trace H.state (ring_side ⟨s, runs, hs, h5⟩ ⟨_, rfl⟩)).1⟩

theorem st_in {n : S12.Address} {l : ℕ} {z} (hz : mosaicState x n l = some z) {v} (h : (.inl v : TutteSide _) ∈ St x n l) : In z.disk (triangleOf _ v) := by
  obtain ⟨z', hz', h⟩ := h
  cases hz.symm.trans hz'
  exact ⟨v, rfl, h⟩

theorem st_exact {n : S12.Address} {l : ℕ} {z} (hz : mosaicState x n l = some z) : Exact z.disk := by
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz
  exact (state_anti hc (Nat.zero_le l) (P874.requestState_zero hc) hz).1

/-- What a sweep owns was in the disk before it, and is not in the disk after it. -/
theorem own_sweep_in (hr : p.request = .sweep a t u) (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) {T} (hT : Own p T) {z w}
    (hz : mosaicState x a p.first = some z) (hw : mosaicState x a (p.first + p.events.length) = some w) : In z.disk T ∧ ¬ In w.disk T := by
  obtain ⟨i, y, e, H, h1⟩ := (own_sweep hr hp).1 hT
  obtain ⟨c, hc⟩ := P1118.caller_of_trace H.trace
  obtain ⟨v, rfl, hv⟩ := step_at H h1
  have hi : i < p.events.length := (List.getElem?_eq_some_iff.1 H.event).1
  constructor
  · obtain ⟨y', hy', hv'⟩ := at_sub _ hv
    exact ⟨v, rfl, (state_anti hc (Nat.le_add_right _ _) hz hy').2 hv'⟩
  · intro h'
    exact disjoint_left.1 (at_st hc (show p.first + i < p.first + p.events.length by omega)) hv ⟨w, hw, in_all (st_exact hw) h' v rfl⟩

/-- What was in the disk before a sweep goes to the sweep or is in the disk after it. -/
theorem sweep_cover (hr : p.request = .sweep a t u) (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) {T} {z w}
    (hz : mosaicState x a p.first = some z) (hw : mosaicState x a (p.first + p.events.length) = some w) (hT : In z.disk T) : Own p T ∨ In w.disk T := by
  have key : ∀ i ≤ p.events.length, ∀ y, mosaicState x a (p.first + i) = some y → Own p T ∨ In y.disk T := by
    intro i
    induction i with
    | zero => intro _ y hy; cases hz.symm.trans hy; exact .inr hT
    | succ i ih =>
      intro hi y hy
      obtain ⟨y', H⟩ := step_of hp (List.getElem?_eq_getElem (show i < p.events.length by omega))
      obtain ⟨c, hc⟩ := P1118.caller_of_trace H.trace
      rcases ih (by omega) y' H.state with h1 | h1
      · exact .inl h1
      · obtain ⟨y'', -, -, -, -, h5⟩ := step_data hc H.trace
        rw [Nat.add_assoc] at h5
        cases hy.symm.trans h5
        rcases step_cover H.exact H.valid h1 with h2 | h2 | h2
        · exact .inl ((own_sweep hr hp).2 ⟨i, y', _, H, .inl h2⟩)
        · exact .inl ((own_sweep hr hp).2 ⟨i, y', _, H, .inr h2⟩)
        · exact .inr h2
  exact key _ le_rfl w hw

theorem own_terminal (hr : p.request = .terminal a t) (hp : (finiteMosaicPieces x P h m)[j]? = some p) {z} (hz : p.after = some z) {T} : Own p T ↔ In z.disk T := by
  unfold Own In
  have h1 : ∃ D, p.terminalCell = some D ∧ range D.dart = range z.disk.dart := by
    unfold MosaicPiece.terminalCell
    rw [hz, Option.map_some]
    split_ifs
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, P1118.rerootAt_range _ _⟩
  obtain ⟨D, h2, h3⟩ := h1
  simp only [rawSides, hr, h2, Option.map_some, Option.getD_some, mem_sides, h3]

/-- All of an owned triangle lies in the cell. -/
theorem own_cell (hp : (finiteMosaicPieces x P h m)[j]? = some p) (hk : (∃ a t u, p.request = .sweep a t u) ∨ ∃ a t, p.request = .terminal a t) {T} (hT : Own p T) (v) (hv : triangleOf _ v = T) :
    range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val v) ⊆ p.cell := by
  rcases hk with ⟨a, t, u, hr⟩ | ⟨a, t, hr⟩
  · have hg := P1118.piece_get hp
    rw [hr] at hg
    obtain ⟨i, z, e, H, h1⟩ := (own_sweep hr hg).1 hT
    obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 H.event
    have h4 : e.child.cell ∪ exposedOperation x.2.1 z e ⊆ p.cell := by
      unfold MosaicPiece.cell
      rw [hr]
      refine subset_iUnion_of_subset ⟨i, h2⟩ ?_
      simp only [Fin.getElem_fin, h3, H.before, Option.map_some, Option.getD_some]
      exact subset_rfl
    refine Subset.trans ?_ h4
    rcases h1 with h1 | ⟨s, runs, hs, w, hw, h1⟩
    · have hx := (P1118.child_fit H.trace).exact
      exact (disk_side hx (in_all hx h1 v hv)).trans subset_union_left
    · refine Subset.trans ?_ subset_union_right
      obtain ⟨i, q1, q2, q3⟩ := side_flag.1 h1
      unfold exposedOperation
      rw [hs]
      exact (P1312.slice_flag q1 q2 q3 (hv.trans hw.symm)).trans subset_union_left
  · have hv' : p.after.isSome ∨ p.after = none := by cases p.after <;> simp
    rcases hv' with h1 | h1
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h1
      have h2 := (own_terminal hr hp hz).1 hT
      have hg := P1118.piece_get hp
      rw [hr] at hg
      have hs : mosaicState x a p.first = some z := by rw [← hz, hg]; rfl
      have hx := st_exact hs
      unfold MosaicPiece.cell; rw [hr]
      simp only [hz, Option.map_some, Option.getD_some]
      exact disk_side hx (in_all hx h2 v hv)
    · obtain ⟨w, -, hm⟩ := hT
      simp [rawSides, hr, MosaicPiece.terminalCell, h1] at hm
end piece

end CriticalFK.P2130
#print axioms CriticalFK.P2130.own_cell
#print axioms CriticalFK.P2130.sweep_cover
