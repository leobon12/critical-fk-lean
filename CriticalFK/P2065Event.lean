import CriticalFK.P2065Same
import CriticalFK.P2065Step

/-! P2065: an admissible step of the targeted exploration is an event of the peeling in the map, and no other event occurs. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P2065
open I01 S03 S08 S48 P490 P656 P659 F14

theorem raw_of {D : Filling} {g : Step} {C N : Filling} (h : P480.FAttach D g C N) : ∃ C' R : Piece D, Raw D g C' R := by
  obtain ⟨C', E', rfl, rfl, h⟩ := h
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨h1, E₀, r, e, h2, h3, h4, h5, h6⟩ := h
    exact ⟨C', ⟨E₀, fun a => e (.inl (.inr a))⟩, h1, h3, e, h4, h5, fun _ => rfl⟩
  · obtain ⟨h1, E₀, r, e, h2, h3, h4, h5, h6⟩ := h
    exact ⟨C', ⟨E₀, fun a => e (.inl (.inl a))⟩, h1, h3, e, h4, h5, fun _ => rfl⟩
  · obtain ⟨h0, h1, E₀, r, e, h2, h3, h4, h5, h6⟩ := h
    exact ⟨C', ⟨E₀, fun a => e (.inl (.inl (.inr a)))⟩, h0, h1, h3, e, h4, h5, fun _ => rfl⟩

variable {k : ℕ} {M : ST1.F (ST4.size k)} {m : ST1.MarkTriple (ST1.representative M).1.val}
  {z : PeelState (ST1.representative M)} {F : Filling} {r : DiskDart F.2 ≃ DiskDart z.disk.filling.2}

theorem model_of (hr : Rooted z F r) (h0 : 0 < F.1) {α : Type} {flip next : α → α} {crossed : α → Prop} {root : α} {e : α ≃ DiskDart F.2}
    (h : IsJoin F flip next crossed root e) : ActiveModel z flip next crossed root (e.trans r) := by
  obtain ⟨i, hi⟩ := hr.1
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_, ?_⟩
  · simp only [Equiv.trans_apply]; rw [h.1, hi.2.1]
  · simp only [Equiv.trans_apply]; rw [h.2.1, hi.2.2.1]
  · simp only [Equiv.trans_apply]; rw [h.2.2.1, hi.2.2.2.1]
  · have h1 := boundary_get_eq (atRoot z.disk F r) h0 (h.2.2.2 0 h0)
    rw [hr.2] at h1
    exact (Option.some.inj h1).symm

/-- For a ring behind the active edge the coin is the sign of its loop. -/
theorem face_coin (hl : Located z.disk) (hv : z.Valid) (hr : Rooted z F r) {s : Side} {runs : List ℕ} {C N : Filling}
    (h : P480.FAttach F (.face s runs) C N) (u : Seeds) :
    rootCoin (sam m u) (atRoot z.disk F r) = sd (loopSign u (rk (atRoot z.disk F r))) := by
  obtain ⟨C', R, h0, h1, h2, e, he, -⟩ := raw_of h
  have hp : 0 < F.1 := by rw [hr.per, valid_perimeter hv]; simp [SideLengths.perimeter]
  obtain ⟨-, t, ht⟩ := ring_key (m := m) hl hv hr h0 h1 (by rw [← hr.per]; exact h2) (model_of hr hp he)
  rw [(ht u).1, ← (ht u).2]; rfl

theorem fits_unique {s s' : Side} {g : Step} (h : P480.Fits s g) (h' : P480.Fits s' g) : (∃ t j, g = .bridge t j) ∨ s = s' := by
  rcases g with ⟨t, j⟩ | ⟨t, runs⟩
  · exact .inl ⟨t, j, rfl⟩
  · exact .inr (h.symm.trans h')

/-- **An admissible step is an event.** -/
theorem event_of (hl : Located z.disk) (hv : z.Valid) (hr : Rooted z F r) {g : Step} {C N : Filling} {c : SideLengths}
    (h : P480.FAttach F g C N) (hc : lengthStep z.frame.lengths g = some c) {u : Seeds}
    (hs : P480.Fits (rootCoin (sam m u) (atRoot z.disk F r)) g) :
    ∃ a, IsPeelEvent (sam m u) z a ∧ a.step = g ∧ a.after.frame.lengths = c ∧ ∃ r', Rooted a.after N r' := by
  obtain ⟨C', R, hR⟩ := raw_of h
  obtain ⟨a, ha⟩ := raw_complete (x := sam m u) hv hl.toPlaced hr hR hs (by rw [hc]; simp)
  obtain ⟨L⟩ := event_lift hr ha
  have hf := event_fits_root (x := sam m u) hl hr ha
  have h1 := P480.FAttach.unique (hr.per.trans (valid_perimeter hv)) ⟨_, _, rfl, rfl, L.attach⟩ h hf hs (by rw [ha.2.2.2.1]; simp) (by rw [hc]; simp)
  have h2 : L.filling = N := h1.2.2
  refine ⟨a, ha, h1.1, ?_, h2 ▸ ⟨_, L.rooted⟩⟩
  have := ha.2.2.2.1
  rw [h1.1, hc] at this
  exact (Option.some.inj this).symm

/-- **An event is an admissible step.** -/
theorem step_of (hl : Located z.disk) (hr : Rooted z F r) {u : Seeds} {a : PeelEvent (ST1.representative M)} (ha : IsPeelEvent (sam m u) z a) {σ : Bool}
    (hσ : rootCoin (sam m u) (atRoot z.disk F r) = sd σ) : ∃ N, TargetSplit F σ (z.frame.lengths.left + 1) a.step a.child.filling N ∧
      slotDestination F.1 (z.frame.lengths.left + 1) [a.step] = some (1, a.after.frame.lengths.left + 1) := by
  obtain ⟨L⟩ := event_lift hr ha
  have hf := event_fits_root (x := sam m u) hl hr ha
  rw [hσ] at hf
  exact ⟨L.filling, split_of (hr.per.trans (valid_perimeter ha.1)) ⟨_, _, rfl, rfl, L.attach⟩ hf ha.2.2.2.1⟩

end CriticalFK.P2065
