import CriticalFK.P2138Lists
import CriticalFK.P2046Spot
import CriticalFK.P1343Ring
import CriticalFK.P1118Pieces
import CriticalFK.P1159Sweep

/-! P2138, one sweep: the sides which a step takes off are the active side, the ring and the darts of the child; their numbers are read from the raw word
(`step_length`), so the place of a side of a child is a sum (`sweep_get`). The darts of different steps are different (`P872.at_disj`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2138
open I01 S03 P1856 P872

/-! ### Numbers of the raw word -/

/-- Number of the ring sides of a step. -/
def ringLen : F14.Step → ℕ
  | .bridge _ _ => 0
  | .face s runs => ((List.finRange (runWord s runs).length).filter fun i : Fin (runWord s runs).length => 0 ≤ P1172.baseNumber s runs i ∧ P1172.baseNumber s runs i < runs.length).length

def headLen (w : S08.RawMove × StepDecoration) : ℕ := 1 + ringLen w.2.1
def fullLen (w : S08.RawMove × StepDecoration) : ℕ := headLen w + (diskDarts w.2.2.2).length

/-- The first side of the child number k. -/
def offset (W : List (S08.RawMove × StepDecoration)) (k : ℕ) : ℕ := ((W.take k).map fullLen).sum + ((W[k]?).map headLen).getD 0

/-! ### One disk -/
section disk
variable {n : ℕ+} {M : ST1.Decorated n}

theorem pairs_nodup (n : ℕ) : ((List.finRange n).flatMap fun i => [(i,false),(i,true)]).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ => by simp, (List.nodup_finRange _).imp fun {i j} hij => ?_⟩
  intro a h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  apply hij
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> exact congrArg Prod.fst h2

theorem darts_nodup {p : ℕ} (D : Disk p) : (diskDarts D).Nodup := by
  cases D with
  | inl u => exact List.nodup_nil
  | inr T => exact pairs_nodup T.1

theorem sides_length (D : EmbeddedDisk M) : D.sides.length = (diskDarts D.filling.2).length := List.length_map _

theorem mem_sides {D : EmbeddedDisk M} {d} : d ∈ D.sides ↔ d ∈ range D.dart :=
  ⟨fun h => (List.mem_map.1 h).imp fun _ h => h.2, fun ⟨a, h⟩ => h ▸ P2046.side_mem D a⟩

/-- The active side is no side of a triangle. -/
theorem active_base {z : PeelState M} (hz : z.frame.active ∈ z.disk.boundary) (hx : Exact z.disk) {t} : (.inl t : TutteSide M) ∉ z.activeSides := by
  intro h
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  obtain ⟨a, ha⟩ := mem_sides.1 h1
  have h2 : sideNumber (.inl t : TutteSide M) = z.frame.active := by simpa using h2
  obtain ⟨r, hr, h3⟩ : ∃ r, P490.Slot z.disk.filling.2 r ∧ sideNumber (z.disk.dart r) = z.frame.active := by
    obtain ⟨i, -, r, h3, h4⟩ := (P656.boundary_mem _).1 hz
    exact ⟨r, ⟨i, h3⟩, h4⟩
  have h4 := P656.sideNumber_injective (h3.trans h2.symm)
  exact hr.uncrossed ((hx.2.1 r).2 ⟨t, h4⟩)

/-- There is one active side. -/
theorem active_length {z : PeelState M} (hz : z.frame.active ∈ z.disk.boundary) (hi : Function.Injective z.disk.dart) : z.activeSides.length = 1 := by
  obtain ⟨r, h3⟩ : ∃ r, sideNumber (z.disk.dart r) = z.frame.active := by
    obtain ⟨i, -, r, -, h4⟩ := (P656.boundary_mem _).1 hz
    exact ⟨r, h4⟩
  have h1 : z.disk.sides.Nodup := (darts_nodup _).map hi
  have h2 : z.activeSides = [z.disk.dart r] := by
    have h4 : z.activeSides.Nodup := h1.filter _
    have h5 : ∀ d, d ∈ z.activeSides ↔ d = z.disk.dart r := fun d => by
      unfold PeelState.activeSides
      rw [List.mem_filter, mem_sides]
      simp only [decide_eq_true_eq]
      exact ⟨fun h => P656.sideNumber_injective (h.2.trans h3.symm), by rintro rfl; exact ⟨⟨r, rfl⟩, h3⟩⟩
    exact List.perm_singleton.1 ((List.perm_ext_iff_of_nodup h4 (List.nodup_singleton _)).2 fun d => by rw [h5, List.mem_singleton])
  rw [h2]; rfl

/-- The triangles of a slice lie in the slice. -/
theorem slice_side {r : RingPanel M} {lo hi : ℕ} {t} (h : (.inl t : TutteSide M) ∈ r.sides lo hi) : range (ST1.flagInclusion M.1.val t) ⊆ r.slice lo hi := by
  obtain ⟨u, h1, h2⟩ := List.mem_map.1 h
  obtain rfl := Sum.inl.inj h2
  obtain ⟨i, h3, h4⟩ := List.mem_filterMap.1 h1
  have h5 := (List.mem_filter.1 h3).2
  simp only [decide_eq_true_eq] at h5
  exact subset_iUnion₂_of_subset u ⟨i, h5.1, h5.2, u, h4, rfl⟩ subset_rfl

theorem ring_crossed {r : RingPanel M} {lo hi : ℕ} {d} (h : d ∈ r.sides lo hi) : ∃ t, d = .inl t :=
  (List.mem_map.1 h).imp fun _ h => h.2.symm

theorem disk_side {D : EmbeddedDisk M} (hD : Exact D) {t} (h : (.inl t : TutteSide M) ∈ range D.dart) : range (ST1.flagInclusion M.1.val t) ⊆ D.cell :=
  hD.good.range_subset h
end disk

/-! ### One step -/
section step
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}

theorem ring_length (hz : Exact z.disk) (h : IsPeelEvent x z e) {s runs} (hs : e.step = .face s runs) : ((facePanel x z e).sides 0 (facePanel x z e).outer).length = ringLen e.step := by
  obtain ⟨-, -, -, e₀, h1, h2, h3, -⟩ := P1343.event_face h hs
  have hx : ∃ g, FacePanelIdentification x z s runs e.child e.after.disk g := ⟨e₀, h1, h2, h3⟩
  have hF : facePanel x z e = ⟨(runWord s runs).length, runs.length, fun i => P1172.baseNumber s runs i,
      fun i => crossedFlag (z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i])))),
      fun i => (faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i).map (fun b => sideNumber (z.disk.dart (hx.choose b))),
      fun i => (runWord s runs)[i]⟩ := by
    unfold facePanel; rw [hs]; exact dite_eq_left hx
  rw [hF, hs]
  unfold RingPanel.sides ringLen
  have h4 : ∀ i : Fin (runWord s runs).length, ∃ u, crossedFlag (z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i])))) = some u := fun i => by
    obtain ⟨u, hu⟩ := (hz.2.1 _).1 ((hx.choose_spec.1.2.2.1 (.inr (i, (runWord s runs)[i]))).1 trivial)
    exact ⟨u, by rw [hu]; rfl⟩
  choose u hu using h4
  rw [List.length_map]
  dsimp only
  rw [show (fun i : Fin (runWord s runs).length => crossedFlag (z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i]))))) = some ∘ u from funext hu,
    List.filterMap_eq_map, List.length_map]

/-- The sides of one step, counted by the raw word. -/
theorem step_length (hz : Exact z.disk) (h : IsPeelEvent x z e) : (P2046.stepSides (some z) e (facePanel x)).length = fullLen (eventDecoration e) := by
  have h1 := active_length (P874.active_boundary h.1) h.1.1
  have h2 := sides_length e.child
  unfold P2046.stepSides fullLen headLen
  simp only [List.length_append, h1, h2]
  cases hs : e.step with
  | bridge s j => simp [eventDecoration, hs, ringLen]
  | face s runs => 
    have h3 := ring_length hz h hs
    simp only [eventDecoration]
    rw [h3]
end step

/-! ### One sweep -/
section sweep
variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x} {j : ℕ} {a : S12.Address} {t u : MosaicTime}

/-- The step number i of a sweep. -/
structure Step (p : MosaicPiece x) (a : S12.Address) (i : ℕ) (z : PeelState (ST1.representative x.2.1.1.1)) (e : PeelEvent (ST1.representative x.2.1.1.1)) : Prop where
  event : p.events[i]? = some e
  before : p.eventBefore i = some z
  trace : (mosaicTrace x a)[p.first + i]? = some e
  state : mosaicState x a (p.first + i) = some z
  valid : IsPeelEvent x.2.1 z e
  exact : Exact z.disk

theorem step_of (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) {i : ℕ} {e} (he : p.events[i]? = some e) : ∃ z, Step p a i z e := by
  have h1 := P1118.sweep_event hp he
  obtain ⟨c, hc⟩ := P1118.caller_of_trace h1
  obtain ⟨z, hz, hv, hx, -, -⟩ := step_data hc h1
  refine ⟨z, he, ?_, h1, hz, hv, hx⟩
  unfold MosaicPiece.eventBefore
  split_ifs with h0
  · subst h0
    rw [← hz, hp]; rfl
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.1 he
    have h3 : p.events[i]? = some p.events[i] := List.getElem?_eq_getElem (by omega)
    obtain ⟨z', -, -, -, -, h4⟩ := step_data hc (P1118.sweep_event hp h3)
    rw [Nat.succ_sub_one, h3, Option.map_some, ← hz, ← h4]; rfl

theorem sweep_join (hr : p.request = .sweep a t u) :
    p.sides = ((List.finRange p.events.length).map fun i : Fin p.events.length => P2046.stepSides (p.eventBefore i) (p.events.get i) (facePanel x.2.1)).flatten := by
  obtain ⟨q, i, l, z, w, L, o, o'⟩ := p
  obtain rfl : q = .sweep a t u := hr
  exact P2046.sweep_sides ..

/-- **The sides of a sweep.** The step number i begins at a place which the raw word knows. -/
theorem sweep_get (hr : p.request = .sweep a t u) (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) (n : ℕ) (d) : p.sides[n]? = some d ↔
    ∃ i z e l, Step p a i z e ∧ (P2046.stepSides (some z) e (facePanel x.2.1))[l]? = some d ∧
      n = (((p.events.map eventDecoration).take i).map fullLen).sum + l := by
  rw [sweep_join hr, flatten_get]
  have h1 : ∀ i e z, Step p a i z e → ((List.finRange p.events.length).map fun i : Fin p.events.length =>
      P2046.stepSides (p.eventBefore i) (p.events.get i) (facePanel x.2.1))[i]? = some (P2046.stepSides (some z) e (facePanel x.2.1)) := fun i e z H => by
    obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 H.event
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using h2)]
    simp [H.before, h3]
  have h2 : ((List.finRange p.events.length).map fun i : Fin p.events.length =>
      P2046.stepSides (p.eventBefore i) (p.events.get i) (facePanel x.2.1)).map List.length = (p.events.map eventDecoration).map fullLen := by
    apply List.ext_getElem?
    intro i
    have h3 : ((p.events.map eventDecoration).map fullLen)[i]? = (p.events[i]?).map fun e => fullLen (eventDecoration e) := by
      rw [List.getElem?_map, List.getElem?_map, Option.map_map]; rfl
    rw [List.getElem?_map, h3]
    cases he : p.events[i]? with
    | none =>
      rw [List.getElem?_eq_none (by simpa using List.getElem?_eq_none_iff.1 he)]; rfl
    | some e =>
      obtain ⟨z, H⟩ := step_of hp he
      rw [h1 i e z H, Option.map_some, step_length H.exact H.valid]; rfl
  simp only [List.map_take, h2]
  constructor
  · rintro ⟨i, l, k, h3, h4, h5⟩
    have h6 : i < p.events.length := by
      obtain ⟨h6, -⟩ := List.getElem?_eq_some_iff.1 h3
      simpa using h6
    obtain ⟨z, H⟩ := step_of hp (List.getElem?_eq_getElem h6)
    obtain rfl := Option.some.inj ((h1 _ _ _ H).symm.trans h3)
    exact ⟨i, z, _, k, H, h4, h5⟩
  · rintro ⟨i, z, e, l, H, h3, h4⟩
    exact ⟨i, _, l, h1 _ _ _ H, h3, h4⟩

theorem step_split (z : PeelState (ST1.representative x.2.1.1.1)) (e : PeelEvent (ST1.representative x.2.1.1.1)) :
    ∃ A, P2046.stepSides (some z) e (facePanel x.2.1) = (z.activeSides ++ A) ++ e.child.sides ∧
      ∀ d ∈ A, ∃ s runs, e.step = .face s runs ∧ d ∈ (facePanel x.2.1 z e).sides 0 (facePanel x.2.1 z e).outer := by
  cases hs : e.step with
  | bridge s l => exact ⟨[], by unfold P2046.stepSides; simp only [hs], fun d hd => by simp at hd⟩
  | face s runs => exact ⟨_, by unfold P2046.stepSides; simp only [hs], fun d hd => ⟨s, runs, rfl, hd⟩⟩

/-- A step: first the active side and the ring, then the child. -/
theorem step_get {i z e} (H : Step p a i z e) (l : ℕ) (d) : (P2046.stepSides (some z) e (facePanel x.2.1))[l]? = some d ↔
    (l < headLen (eventDecoration e) ∧ (d ∈ z.activeSides ∨ ∃ s runs, e.step = .face s runs ∧ d ∈ (facePanel x.2.1 z e).sides 0 (facePanel x.2.1 z e).outer) ∧
      (P2046.stepSides (some z) e (facePanel x.2.1))[l]? = some d) ∨
    ∃ l', l = headLen (eventDecoration e) + l' ∧ e.child.sides[l']? = some d := by
  have h0 := step_length H.exact H.valid
  obtain ⟨A, hA, h1⟩ := step_split (x := x) z e
  have h2 : (z.activeSides ++ A).length = headLen (eventDecoration e) := by
    rw [hA, List.length_append, sides_length e.child] at h0
    exact Nat.add_right_cancel h0
  rw [hA]
  constructor
  · intro h3
    rcases Nat.lt_or_ge l (headLen (eventDecoration e)) with h4 | h4
    · refine .inl ⟨h4, ?_, h3⟩
      rw [List.getElem?_append_left (by omega)] at h3
      exact (List.mem_append.1 (List.mem_of_getElem? h3)).imp id (h1 d)
    · rw [List.getElem?_append_right (by omega), h2] at h3
      exact .inr ⟨_, (Nat.add_sub_cancel' h4).symm, h3⟩
  · rintro (⟨-, -, h3⟩ | ⟨l', rfl, h3⟩)
    · exact h3
    · rw [List.getElem?_append_right (by omega), h2, Nat.add_sub_cancel_left, h3]

/-- A triangle of the ring lies in the operation. -/
theorem ring_side {z e} {v} (h : ∃ s runs, e.step = .face s runs ∧ (.inl v : TutteSide _) ∈ (facePanel x.2.1 z e).sides 0 (facePanel x.2.1 z e).outer) :
    range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val v) ⊆ exposedOperation x.2.1 z e := by
  obtain ⟨s, runs, hs, h⟩ := h
  unfold exposedOperation
  rw [hs]
  exact (slice_side h).trans subset_union_left

/-- **A side of a child number k of a sweep.** -/
theorem child_place (hr : p.request = .sweep a t u) (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) {k : ℕ} {e} (he : p.events[k]? = some e) {n' : ℕ} {d}
    (hd : e.child.sides[n']? = some d) : p.sides[offset (p.events.map eventDecoration) k + n']? = some d := by
  obtain ⟨z, H⟩ := step_of hp he
  refine (sweep_get hr hp _ _).2 ⟨k, z, e, _, H, (step_get H _ _).2 (.inr ⟨n', rfl, hd⟩), ?_⟩
  unfold offset
  rw [List.getElem?_map, he]
  simp only [Option.map_some, Option.getD_some, Nat.add_assoc]

/-- **A triangle of the child number k stands at no other place of the sweep.** -/
theorem child_only (hr : p.request = .sweep a t u) (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) {k : ℕ} {e} (he : p.events[k]? = some e) {n : ℕ} {v}
    (hv : (.inl v : TutteSide _) ∈ range e.child.dart) (hn : p.sides[n]? = some (.inl v)) :
    ∃ n', n = offset (p.events.map eventDecoration) k + n' ∧ e.child.sides[n']? = some (.inl v) := by
  obtain ⟨i, z, e', l, H, h1, h2⟩ := (sweep_get hr hp _ _).1 hn
  obtain ⟨z', H'⟩ := step_of hp he
  obtain ⟨c, hc⟩ := P1118.caller_of_trace H.trace
  have h3 := child_at hc H'.trace hv
  have ring : (∃ s runs, e'.step = .face s runs ∧ (.inl v : TutteSide _) ∈ (facePanel x.2.1 z e').sides 0 (facePanel x.2.1 z e').outer) →
      (.inl v : TutteSide _) ∈ At x a (p.first + i) \ range e'.child.dart := fun h4 => exposed_at hc H.trace H.state (ring_side h4 ⟨_, rfl⟩)
  have off : (.inl v : TutteSide _) ∉ z.activeSides := active_base (P874.active_boundary H.valid.1) H.exact
  have h4 : (.inl v : TutteSide _) ∈ At x a (p.first + i) := by
    rcases (step_get H _ _).1 h1 with ⟨-, h5 | h5, -⟩ | ⟨l', -, h5⟩
    · exact absurd h5 off
    · exact (ring h5).1
    · exact child_at hc H.trace (mem_sides.1 (List.mem_of_getElem? h5))
  obtain rfl : i = k := by
    by_contra hik
    exact disjoint_left.1 (at_disj hc (show p.first + i ≠ p.first + k by omega)) h4 h3
  obtain rfl : e' = e := Option.some.inj (H.event.symm.trans he)
  rcases (step_get H _ _).1 h1 with ⟨-, h5 | h5, -⟩ | ⟨l', h6, h5⟩
  · exact absurd h5 off
  · exact absurd hv (ring h5).2
  · refine ⟨l', ?_, h5⟩
    unfold offset
    rw [h2, h6, List.getElem?_map, he]
    simp only [Option.map_some, Option.getD_some, Nat.add_assoc]

/-- Every triangle at a side of a sweep lies in its cell. -/
theorem sweep_cell (hr : p.request = .sweep a t u) (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) {n : ℕ} {v}
    (hn : p.sides[n]? = some (.inl v)) : range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val v) ⊆ p.cell := by
  obtain ⟨i, z, e, l, H, h1, -⟩ := (sweep_get hr hp _ _).1 hn
  obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 H.event
  have h4 : e.child.cell ∪ exposedOperation x.2.1 z e ⊆ p.cell := by
    unfold MosaicPiece.cell
    rw [hr]
    refine subset_iUnion_of_subset ⟨i, h2⟩ ?_
    simp only [Fin.getElem_fin, h3, H.before, Option.map_some, Option.getD_some]
    exact subset_rfl
  refine Subset.trans ?_ h4
  rcases (step_get H _ _).1 h1 with ⟨-, h5 | h5, -⟩ | ⟨l', -, h5⟩
  · exact absurd h5 (active_base (P874.active_boundary H.valid.1) H.exact)
  · exact (ring_side h5).trans subset_union_right
  · exact (disk_side (P1118.child_fit H.trace).exact (mem_sides.1 (List.mem_of_getElem? h5))).trans subset_union_left
end sweep

end CriticalFK.P2138
