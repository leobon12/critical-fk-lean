import CriticalFK.P1312Step
import CriticalFK.P961Positions

/-! P1312: what one step does to the labels, and what a whole sweep does. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1312
open I01 S03 ST1 P872

section step
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)}
  {a : PeelEvent (representative x.1.1)}

theorem word_first {s : F14.Side} {runs : List ℕ} (h : 0 < runs.length) :
    ∃ w, runWord s runs = true :: w := by
  have key : ∀ l : List ℕ, 0 < l.length →
      ∃ w, (l.map (fun r => true :: List.replicate r false)).flatten = true :: w := by
    rintro (_ | ⟨r, l⟩) hl
    · simp at hl
    · exact ⟨_, rfl⟩
  exact key _ (by split_ifs <;> simpa using h)

/-- The first letter of a ring step carries the label of the second root dart. -/
theorem first_base {p q : ℕ} {D : Disk p} {E : Disk q} {w : List Bool} (hw : ∃ v, w = true :: v)
    {i : Fin w.length} (hi : i.val = 0) : faceBase D E w i = some (.inl (.inr true)) := by
  obtain ⟨v, rfl⟩ := hw
  obtain ⟨i, h⟩ := i
  obtain rfl : i = 0 := hi
  rfl

/-- A label which leaves the boundary and does not go to the child. -/
theorem step_leave (hz : Exact z.disk) (hv : IsPeelEvent x z a) {v : ℕ}
    (h1 : v ∈ z.disk.boundary) (h2 : v ∉ a.after.disk.boundary) (h3 : v ∉ a.child.boundary) :
    Lies _ (activeEdgeTrace z) v ∧ ∀ s runs, a.step = .face s runs →
      (∃ i : Fin (facePanel x z a).length, i.val = 0) ∧
      ∀ i : Fin (facePanel x z a).length, i.val = 0 → ∃ v', (facePanel x z a).label i = some v' ∧
        ∀ A, Lies (representative x.1.1) A v' → Lies (representative x.1.1) A v := by
  obtain ⟨-, -, -, -, h⟩ := hv
  rcases a with ⟨st, ins, C, E⟩
  rcases st with ⟨s, j⟩ | ⟨s, runs⟩
  · cases ins with
    | face => exact h.elim
    | bridge s' j' q =>
      obtain ⟨-, -, -, h, -⟩ := h
      refine ⟨?_, fun s runs hs => by simp at hs⟩
      dsimp only at h2 h3
      split_ifs at h
      · rcases (bridge_labels hz h).1 h1 with h | h | h
        · exact absurd h h3
        · exact absurd h h2
        · exact h
      · rcases (bridge_labels hz h).1 h1 with h | h | h
        · exact absurd h h2
        · exact absurd h h3
        · exact h
  · cases ins with
    | bridge => exact h.elim
    | face s' d rep c =>
      obtain ⟨-, -, ⟨hpos, -, -, e₀, q1, q2, q3, -⟩, -⟩ := h
      have hex : ∃ e, FacePanelIdentification x z s runs C E.disk e := ⟨e₀, q1, q2, q3⟩
      rcases (face_labels hz hex.choose_spec).1 h1 with h | h | h
      · exact absurd h h3
      · exact absurd h h2
      refine ⟨h.2, fun s1 runs1 hs1 => ?_⟩
      have key : ∀ r : RingPanel (representative x.1.1), r = facePanel x z ⟨.face s runs, .face s' d rep c, C, E⟩ →
          (∃ i : Fin r.length, i.val = 0) ∧ ∀ i : Fin r.length, i.val = 0 →
            ∃ v', r.label i = some v' ∧
              ∀ A, Lies (representative x.1.1) A v' → Lies (representative x.1.1) A v := by
        intro r hr
        simp only [facePanel, dite_eq_left hex] at hr
        subst hr
        have hw := word_first (s := s) hpos
        refine ⟨⟨⟨0, ?_⟩, rfl⟩, fun i hi => ⟨_, ?_, h.1⟩⟩
        · obtain ⟨w, hw⟩ := hw
          simp [hw]
        · exact congrArg (Option.map _) (first_base hw hi)
      exact key _ rfl

/-- A label which enters the boundary is a base of the exposed ring. -/
theorem step_enter (hz : Exact z.disk) (hv : IsPeelEvent x z a) {v : ℕ}
    (h1 : v ∉ z.disk.boundary) (h2 : v ∈ a.after.disk.boundary) :
    Lies _ (exposedOperation x z a) v := by
  obtain ⟨-, -, -, -, h⟩ := hv
  rcases a with ⟨st, ins, C, E⟩
  rcases st with ⟨s, j⟩ | ⟨s, runs⟩
  · cases ins with
    | face => exact h.elim
    | bridge s' j' q =>
      obtain ⟨-, -, -, h, -⟩ := h
      split_ifs at h
      · exact absurd ((bridge_labels hz h).2 (Or.inr h2)) h1
      · exact absurd ((bridge_labels hz h).2 (Or.inl h2)) h1
  · cases ins with
    | bridge => exact h.elim
    | face s' d rep c =>
      obtain ⟨-, -, ⟨hpos, -, -, e₀, q1, q2, q3, -⟩, -⟩ := h
      have hex : ∃ e, FacePanelIdentification x z s runs C E.disk e := ⟨e₀, q1, q2, q3⟩
      rcases (face_labels hz hex.choose_spec).2 h2 with h | ⟨i, b, hb, hv⟩
      · exact absurd h h1
      have key : ∀ r : RingPanel (representative x.1.1), r = facePanel x z ⟨.face s runs, .face s' d rep c, C, E⟩ →
          ∃ i : Fin r.length, r.label i = some v := by
        intro r hr
        simp only [facePanel, dite_eq_left hex] at hr
        subst hr
        exact ⟨i, (congrArg (Option.map _) hb).trans (congrArg some hv)⟩
      obtain ⟨i, hi⟩ := key _ rfl
      exact (panel_label hz (Nat.zero_le _) (panel_bound rfl i) hi).mono subset_union_left

theorem active_exposed : activeEdgeTrace z ⊆ exposedOperation x z a := by
  unfold exposedOperation
  split
  · exact subset_rfl
  · exact subset_union_right

end step

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (representative x.2.1.1.1)}

/-- The entries of the frame of a state are on its boundary. -/
theorem frame_boundary (hc : mosaicCaller x n = some c) {l : ℕ} {z}
    (hz : mosaicState x n l = some z) (hp : 0 < z.disk.filling.1) {v : ℕ}
    (hv : v = z.frame.active ∨ v = z.frame.target ∨ ∃ s, v ∈ z.frame.sideList s) :
    v ∈ z.disk.boundary := by
  rw [P874.requestState_eq hc] at hz
  unfold P874.stateAt at hz
  split_ifs at hz with h0
  · cases hz
    rw [← P656.boundary_length] at hp
    have hget : ∀ (s t : ℕ), (t < c.disk.boundary.length) →
        ((c.disk.boundary.rotate s)[t]?).getD 0 ∈ c.disk.boundary := by
      intro s t ht
      rw [List.getElem?_eq_getElem (by simpa using ht), Option.getD_some]
      exact List.mem_rotate.mp (List.getElem_mem _)
    rcases hv with rfl | rfl | ⟨s, hv⟩
    · exact hget _ _ (Nat.mod_lt _ hp)
    · exact hget _ _ hp
    · exact P961.frameAt_mem hv
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hz
    obtain ⟨_, _, hv', _⟩ := step_data hc he
    obtain ⟨_, _, i, hi⟩ := hv'.2.1
    have hs : v ∈ e.after.frame.slots.reverse := by
      rcases hv with rfl | rfl | ⟨s, hv⟩
      · simp [S08.SlotFrame.slots]
      · simp [S08.SlotFrame.slots]
      · cases s <;> simp only [S08.SlotFrame.sideList] at hv <;> simp [S08.SlotFrame.slots, hv]
    rw [hi] at hs
    exact List.mem_rotate.mp hs

/-- The operation of step `j` covers the edge with the label `v`. -/
def Covered (x : PalmSample) (n : S12.Address) (v j : ℕ) : Prop :=
  ∃ z e, mosaicState x n j = some z ∧ (mosaicTrace x n)[j]? = some e ∧
    Lies _ (e.child.cell ∪ exposedOperation x.2.1 z e) v

/-- A label which is on the boundary at only one end of a run of steps is covered by one of them. -/
theorem sweep_label (hc : mosaicCaller x n = some c) {v : ℕ} (d : ℕ) :
    ∀ {l : ℕ} {z w}, mosaicState x n l = some z → mosaicState x n (l + d) = some w →
      l + d ≤ (mosaicTrace x n).length →
      ¬ (v ∈ z.disk.boundary ↔ v ∈ w.disk.boundary) → ∃ j, l ≤ j ∧ j < l + d ∧ Covered x n v j := by
  induction d with
  | zero => intro l z w hz hw _ h; cases hz.symm.trans hw; exact absurd Iff.rfl h
  | succ d ih =>
    intro l z w hz hw hlen h
    have he : (mosaicTrace x n)[l]? = some (mosaicTrace x n)[l] := List.getElem?_eq_getElem (by omega)
    set e := (mosaicTrace x n)[l]
    obtain ⟨z', hz', hv, hx, -, hs⟩ := step_data hc he
    cases hz.symm.trans hz'
    by_cases h1 : v ∈ z.disk.boundary ↔ v ∈ e.after.disk.boundary
    · obtain ⟨j, h2, h3, h4⟩ := ih hs (by rw [← hw]; congr 1; omega) (by omega) (by rwa [← h1])
      exact ⟨j, by omega, by omega, h4⟩
    · refine ⟨l, le_rfl, by omega, z, e, hz, he, ?_⟩
      by_cases h2 : v ∈ z.disk.boundary
      · have h3 : v ∉ e.after.disk.boundary := fun h => h1 (iff_of_true h2 h)
        by_cases h4 : v ∈ e.child.boundary
        · exact (boundary_lies h4).mono subset_union_left
        · exact (step_leave hx hv h2 h3 h4).1.mono (active_exposed.trans subset_union_right)
      · have h3 : v ∈ e.after.disk.boundary := by by_contra h; exact h1 (iff_of_false h2 h)
        exact (step_enter hx hv h2 h3).mono subset_union_right

end CriticalFK.P1312
