import CriticalFK.P1697Fine
import CriticalFK.P1647Slots
import CriticalFK.P1647Rim
import CriticalFK.P1645Finite
import CriticalFK.P964Pool
import CriticalFK.P1337Mark
import CriticalFK.P1665Kids
import CriticalFK.P1665Stop

/-! P1697: labels of one caller and of a disk which it cuts off, for one sample: the places on the two boundary lists differ, up to
multiples of the perimeter, by a number which depends on the step only. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1697
open I01 S08 P1163 P560 P965 P1645 P1647

variable {x : PalmSample} {n a : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

theorem all_targets (h : c.originalRim ≠ []) (j : ℕ) : ∃ u, c.targetAt x.2.1 j = some u ∧ u ∈ c.originalRim := by
  have h0 := List.length_pos_iff.2 h
  have h1 : ∃ u, c.targetAt x.2.1 j = some u := by
    unfold FanCaller.targetAt cyclicSlot
    rw [dite_eq_left h0]
    exact ⟨_, List.getElem?_eq_getElem (Nat.mod_lt _ h0)⟩
  obtain ⟨u, hu⟩ := h1
  exact ⟨u, hu, P964.rim_of_target hu⟩

/-- The position of a label at finite size. -/
theorem label_fin {P U : ℝ} (hc : finiteCaller x a = some c) {j u : ℕ} (hu : c.targetAt x.2.1 j = some u) :
    labelAt (finitePrimary x P U) a j = (c.disk.boundary.idxOf u : ℝ) / c.disk.filling.1 := by
  simp only [labelAt, finitePrimary, hc, callerNode, hu, Sum.elim_inr, id]

/-- A disk which keeps the labels: its step is a bridge, and places on its boundary are places on the boundary of the caller. -/
theorem child_label (hc : mosaicCaller x n = some c) {l : ℕ} {ev} (he : (mosaicTrace x n)[l]? = some ev)
    (hf : (detachedCaller x.2.1 c ev).fresh = false) {u : ℕ} (hr : u ∈ c.originalRim) (hu : u ∈ ev.child.boundary) :
    ∃ s, ev.step = .bridge s ev.child.filling.1 ∧ sideLen x n (l + 1) s ≠ sideLen x n l s ∧ ∃ m : ℤ,
      (c.disk.boundary.idxOf u : ℤ) = targetAt x n + m * rimLen x n + (match s with
        | .left => (ev.child.boundary.idxOf u : ℤ) - sideLen x n l .left
        | .right => 1 + ev.child.boundary.idxOf u + sideLen x n l .right - ev.child.filling.1) := by
  have h0 : 0 < (mosaicTrace x n).length := (Nat.zero_le l).trans_lt (List.getElem?_eq_some_iff.1 he).1
  have K := P964.clear_mosaic n hc
  have he' : ev ∈ callerTrace x.2.1 c := by
    have h1 : (callerTrace x.2.1 c)[l]? = some ev := by simpa [mosaicTrace, hc] using he
    exact List.mem_of_getElem? h1
  obtain ⟨z, hz, hev, -, -, hw⟩ := P872.step_data hc he
  -- the label is on the boundary of the caller
  have hcu : u ∈ c.disk.boundary := by
    rcases P957.detached_shape x.2.1 c ev with ⟨pos, h⟩ | ⟨-, h⟩
    · rw [h] at hf; cases hf
    · have K' := P964.clear_detached K he'
      rw [h] at K'
      have h1 := (K'.el u).2 ⟨hr, hu⟩
      exact ((K.el u).1 (List.mem_of_mem_filter h1)).2
  obtain ⟨s, k, hs⟩ : ∃ s k, ev.step = .bridge s k := by
    cases hs : ev.step with
    | bridge s k => exact ⟨s, k, rfl⟩
    | face s runs => rw [detached_face_fresh _ _ _ _ _ hs] at hf; cases hf
  have hk := (step_lengths hz he).1 s k hs
  obtain ⟨z₀, R, hz₀⟩ := rim_of hc h0
  have hp : ev.child.boundary[ev.child.boundary.idxOf u]? = some u := List.getElem?_idxOf hu
  obtain ⟨h, h1, -, h2⟩ := child_rim hev hs hp (targetAt x n)
  obtain ⟨h3, h4⟩ := side_old hc h0 (Nat.zero_le l) R.state hz h1
  have h5 := h4 (h3.1 (by rw [hz₀]; exact hcu))
  obtain ⟨p, h6, h7⟩ := R.side s h u h5
  have h8 : p = c.disk.boundary.idxOf u := by
    obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 h6
    rw [← q2, R.nodup.idxOf_getElem p q1]
  subst h8
  refine ⟨s, by rw [hs, hk], ?_, ?_⟩
  · have h9 := (bridge_eats hc h0 hz he hs).2.1
    rw [sideLen_eq hw, sideLen_eq hz]
    omega
  · have hl : ∀ s, (sideLen x n l s : ℤ) = (z.frame.sideList s).length := fun s => by rw [sideLen_eq hz]
    have h10 : ∃ m : ℤ, (c.disk.boundary.idxOf u : ℤ) = pos (targetAt x n) s h + m * rimLen x n := by
      rcases h7 with h7 | h7 | h7
      · exact ⟨0, by rw [h7]; ring⟩
      · exact ⟨1, by rw [h7]; ring⟩
      · exact ⟨-1, by rw [h7]; ring⟩
    obtain ⟨m, hm⟩ := h10
    refine ⟨m, ?_⟩
    cases s with
    | left => simp only [pos] at hm h2 ⊢; rw [hl]; generalize m * rimLen x n = q at *; omega
    | right => simp only [pos] at hm h2 ⊢; rw [hl, hk]; generalize m * rimLen x n = q at *; omega

/-- The place of the target. -/
theorem target_place (hc : mosaicCaller x n = some c) {u : ℕ} (hu : c.target x.2.1 = some u) :
    (c.disk.boundary.idxOf u : ℤ) = targetAt x n ∧ ∃ m : ℤ, targetAt x n = c.sourceIndex + sideLen x n 0 .left + 1 + m * rimLen x n := by
  refine ⟨by simp [targetAt, hc, hu], ?_⟩
  have h1 := (rim_facts hc (mosaic_valid hc) (by simp [hu])).2
  rw [sourceAt_eq hc, Int.emod_def] at h1
  exact ⟨-(((c.sourceIndex : ℤ) + sideLen x n 0 .left + 1) / rimLen x n), by linear_combination h1⟩

/-- A stop at the start does not change the labels. -/
theorem start_labels {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {d}
    (hd : terminalEntry x (readMosaicPiece x P q m i (.terminal n .start)) = some d) (hc : mosaicCaller x n = some c) (hp : 0 < c.disk.filling.1) (b : ℕ) (Q U : ℝ) :
    (callerNode x.2.1 d b Q U).2.2.2.2.2.2.2 = (callerNode x.2.1 c b Q U).2.2.2.2.2.2.2 := by
  have key : (∀ j, d.targetAt x.2.1 j = c.targetAt x.2.1 j) ∧ d.disk.boundary = c.disk.boundary := by
    unfold terminalEntry at hd
    obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
    have hc'' : mosaicCaller x n = some c' := hc'
    cases hc.symm.trans hc''
    have hq : mosaicCaller x (readMosaicPiece x P q m i (.terminal n .start)).request.address = some c := hc''
    obtain ⟨z, hz, hD⟩ := Option.map_eq_some_iff.1 hD
    split_ifs at hd with h3
    · cases hd; exact ⟨fun _ => rfl, rfl⟩
    · cases hd
      refine ⟨fun _ => rfl, ?_⟩
      have hfr : c.fresh ≠ true := fun h => h3 ⟨rfl, h⟩
      rw [ite_eq_right (by
        rintro ⟨q1, q2⟩
        exact h3 ⟨q1, by rw [hq] at q2; simpa using q2⟩)] at hD
      have hz0 : z = P872.start x.2.1 c := by
        have h1 : mosaicState x n 0 = some z := hz
        rw [P874.requestState_zero hc] at h1
        exact (Option.some.inj h1).symm
      have hs0 : c.sourceIndex = 0 := ((P964.clear_mosaic n hc).shape.resolve_left fun h => hfr h.1).2
      have hv := mosaic_valid hc
      change D.boundary = _
      rw [← hD, hz0]
      obtain ⟨h4, -, -, h5⟩ := P1665.start_disk hv hp
      obtain ⟨E, r, h6, h7, -⟩ := P1291.rerooted_active c.disk h5
      have h8 : c.disk.boundary.idxOf c.active = 0 := by
        have h9 : 0 < c.disk.boundary.length := by rw [P656.boundary_length]; exact hp
        unfold FanCaller.active
        rw [hs0, List.getElem?_eq_getElem h9, Option.getD_some]
        exact (P656.boundary_nodup _ hv.1).idxOf_getElem _ h9
      rw [h4, h6, P656.atRoot_boundary _ h7, h8, List.rotate_zero]
  obtain ⟨k1, k2⟩ := key
  have k3 : d.disk.filling.1 = c.disk.filling.1 := by rw [← P656.boundary_length, ← P656.boundary_length, k2]
  simp only [callerNode, k1, k2, k3]

end CriticalFK.P1697
