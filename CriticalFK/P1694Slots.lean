import CriticalFK.P1697Finite
import CriticalFK.P866Heights
import CriticalFK.P1579

/-! P1694: slots of one finite caller. A slot of the first rim which a step cuts off is on the boundary up to this step, never later, keeps its distance
from the target, and is not the target. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1694
open I01 S08 P965 P1645 P1647

section
variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

theorem trace_len {l : ℕ} {ev} (he : (mosaicTrace x n)[l]? = some ev) : 0 < (mosaicTrace x n).length :=
  (Nat.zero_le l).trans_lt (List.getElem?_eq_some_iff.1 he).1

theorem side_nodup {b : SlotFrame} (h : b.Valid) (s : F14.Side) : (b.sideList s).Nodup ∧ b.target ∉ b.sideList s ∧ b.active ∉ b.sideList s := by
  unfold SlotFrame.Valid SlotFrame.slots at h
  simp only [List.nodup_cons, List.mem_append, List.mem_reverse, List.mem_singleton, List.nodup_append, List.nodup_reverse, not_or] at h
  cases s with
  | left => exact ⟨h.2.1.1, h.1.1.1, fun h' => h.2.1.2.2 _ h' _ rfl rfl⟩
  | right => exact ⟨h.2.2.1, h.1.2, fun h' => h.2.2.2 _ (.inr rfl) _ h' rfl⟩

/-- **A slot which goes to a disk without a source of its own.** -/
theorem kid_slot (hc : mosaicCaller x n = some c) {l : ℕ} {ev} (he : (mosaicTrace x n)[l]? = some ev)
    (hf : (detachedCaller x.2.1 c ev).fresh = false) {u : ℕ} (hr : u ∈ c.originalRim) (hu : u ∈ ev.child.boundary) :
    ∃ z s, ∃ h : ℕ, mosaicState x n l = some z ∧ z.frame.Valid ∧ ev.step = .bridge s ev.child.filling.1 ∧ u ∈ c.disk.boundary ∧ u ∈ z.disk.boundary ∧
      (z.frame.sideList s)[h]? = some u ∧ u ∉ ev.after.disk.boundary := by
  have K := P964.clear_mosaic n hc
  have he' : ev ∈ callerTrace x.2.1 c := by
    have h1 := he
    rw [P874.requestTrace_eq hc] at h1
    exact List.mem_of_getElem? h1
  obtain ⟨z, hz, hev, -, -, hw⟩ := P872.step_data hc he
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
  have hp : ev.child.boundary[ev.child.boundary.idxOf u]? = some u := List.getElem?_idxOf hu
  obtain ⟨h, h1, h2, -⟩ := child_rim hev hs hp 0
  have hmem : u ∈ z.frame.sideList s := List.mem_of_getElem? h1
  have hzu : u ∈ z.disk.boundary := by
    refine (P866.slots_boundary hev.1 u).1 ?_
    cases s <;> simp only [SlotFrame.sideList] at hmem <;> simp [SlotFrame.slots, hmem]
  refine ⟨z, s, h, hz, hev.1.2.1, by rw [hs, hk], hcu, hzu, h1, fun h3 => ?_⟩
  have h4 := (bridge_eats hc (trace_len he) hz he hs).2.1
  have h5 : (z.frame.sideList s).idxOf u = h := by
    obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 h1
    rw [← q2]; exact (side_nodup hev.1.2.1 s).1.idxOf_getElem _ q1
  rcases P866.height_kept hc (Nat.le_succ l) hz hw hmem h3 hzu with ⟨h6, h7⟩ | ⟨-, h7⟩
  · have := List.idxOf_lt_length_iff.2 h6
    omega
  · omega

theorem kid_gone (hc : mosaicCaller x n = some c) {l l' : ℕ} {ev} (he : (mosaicTrace x n)[l]? = some ev)
    (hf : (detachedCaller x.2.1 c ev).fresh = false) {u : ℕ} (hr : u ∈ c.originalRim) (hu : u ∈ ev.child.boundary) (hl : l < l') {w}
    (hw : mosaicState x n l' = some w) : u ∉ w.disk.boundary := by
  obtain ⟨z, s, h, hz, -, -, -, h1, -, h2⟩ := kid_slot hc he hf hr hu
  exact fun h3 => h2 (P866.slot_between hc (Nat.le_succ l) hl hz (P874.requestState_succ hc he) hw h1 h3)

theorem kid_still (hc : mosaicCaller x n = some c) {l l' : ℕ} {ev} (he : (mosaicTrace x n)[l]? = some ev)
    (hf : (detachedCaller x.2.1 c ev).fresh = false) {u : ℕ} (hr : u ∈ c.originalRim) (hu : u ∈ ev.child.boundary) (hl : l' ≤ l) {w}
    (hw : mosaicState x n l' = some w) : u ∈ w.disk.boundary := by
  obtain ⟨z, s, h, hz, -, -, h0, h1, -, -⟩ := kid_slot hc he hf hr hu
  exact P866.slot_between hc (Nat.zero_le l') hl (P874.requestState_zero hc) hw hz h0 h1

/-- Two different steps cut off different slots. -/
theorem kid_once (hc : mosaicCaller x n = some c) {l l' : ℕ} {ev ev'} (he : (mosaicTrace x n)[l]? = some ev) (he' : (mosaicTrace x n)[l']? = some ev')
    (hf : (detachedCaller x.2.1 c ev).fresh = false) (hf' : (detachedCaller x.2.1 c ev').fresh = false) {u : ℕ} (hr : u ∈ c.originalRim)
    (hu : u ∈ ev.child.boundary) (hu' : u ∈ ev'.child.boundary) : l = l' := by
  obtain ⟨z, s, h, hz, -, -, -, h1, -, -⟩ := kid_slot hc he hf hr hu
  obtain ⟨z', s', h', hz', -, -, -, h1', -, -⟩ := kid_slot hc he' hf' hr hu'
  rcases lt_trichotomy l l' with h2 | h2 | h2
  · exact absurd h1' (kid_gone hc he hf hr hu h2 hz')
  · exact h2
  · exact absurd h1 (kid_gone hc he' hf' hr hu' h2 hz)

theorem state_frame (hc : mosaicCaller x n = some c) {l : ℕ} {z} (hz : mosaicState x n l = some z) {t : ℕ} (ht : c.target x.2.1 = some t) :
    z.Valid ∧ z.frame.target = t := by
  rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at hz
  exact (P1579.state_data (mosaic_valid hc) hz).2 t ht

/-- The target is never cut off. -/
theorem kid_target (hc : mosaicCaller x n = some c) {l : ℕ} {ev} (he : (mosaicTrace x n)[l]? = some ev)
    (hf : (detachedCaller x.2.1 c ev).fresh = false) {u : ℕ} (hr : u ∈ c.originalRim) (hu : u ∈ ev.child.boundary) : c.target x.2.1 ≠ some u := by
  intro ht
  obtain ⟨z, s, h, hz, hv, -, -, -, h1, -⟩ := kid_slot hc he hf hr hu
  exact (side_nodup hv s).2.1 ((state_frame hc hz ht).2 ▸ List.mem_of_getElem? h1)

theorem pointed_mem {z : PeelState (ST1.representative x.2.1.1.1)} (hv : z.Valid) (u : ℕ) : u ∈ z.pointedDisk.boundary ↔ u ∈ z.disk.boundary := by
  obtain ⟨E, r, hE, ⟨i, hr⟩, -⟩ := P1291.pointed_root hv
  rw [hE, P656.atRoot_boundary _ hr, List.mem_rotate]

theorem pointed_rim {z : PeelState (ST1.representative x.2.1.1.1)} (hv : z.Valid) : z.pointedDisk.boundary = P656.frameRim z.frame ∧ z.pointedDisk.boundary.Nodup := by
  obtain ⟨E, r, hE, hr⟩ := P1291.pointed_root hv
  have h1 : z.pointedDisk.boundary = P656.frameRim z.frame := by rw [hE]; exact hr.rim hv
  refine ⟨h1, ?_⟩
  rw [h1, ← P656.frameRim_rotate, List.nodup_rotate, List.nodup_reverse]; exact hv.2.1

/-- Places on the rim of a state, from the active slot on. -/
theorem pointed_place {z : PeelState (ST1.representative x.2.1.1.1)} (hv : z.Valid) :
    z.pointedDisk.boundary.idxOf z.frame.target = z.frame.left.length + 1 ∧
    (∀ h u, z.frame.left[h]? = some u → z.pointedDisk.boundary.idxOf u + h = z.frame.left.length) ∧
    ∀ h u, z.frame.right[h]? = some u → z.pointedDisk.boundary.idxOf u = z.frame.left.length + 2 + h := by
  obtain ⟨h1, h2⟩ := pointed_rim hv
  have key : ∀ i u, z.pointedDisk.boundary[i]? = some u → z.pointedDisk.boundary.idxOf u = i := fun i u h => by
    obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 h
    rw [← q2]; exact h2.idxOf_getElem _ q1
  refine ⟨key _ _ (by rw [h1]; simp [P656.frameRim]), fun h u hu => ?_, fun h u hu => key _ _ ?_⟩
  · have hl := (List.getElem?_eq_some_iff.1 hu).1
    rw [key (z.frame.left.length - h) u ?_]
    · omega
    · rw [h1, P656.frameRim, show z.frame.left.length - h = (z.frame.left.length - 1 - h) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_left (by rw [List.length_reverse]; omega), List.getElem?_reverse (by omega)]
      rw [← hu]; congr 1; omega
  · rw [h1, P656.frameRim, show z.frame.left.length + 2 + h = (z.frame.left.length + 1 + h) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by rw [List.length_reverse]; omega), List.length_reverse,
      show z.frame.left.length + 1 + h - z.frame.left.length = h + 1 by omega, List.getElem?_cons_succ]
    exact hu

/-- **Distance from the target.** A slot which step l' cuts off, in the state l ≤ l' and on the first rim. -/
theorem kid_place (hc : mosaicCaller x n = some c) {l l' : ℕ} {ev} (he : (mosaicTrace x n)[l']? = some ev)
    (hf : (detachedCaller x.2.1 c ev).fresh = false) {u : ℕ} (hr : u ∈ c.originalRim) (hu : u ∈ ev.child.boundary) (hl : l ≤ l') {w}
    (hw : mosaicState x n l = some w) :
    ∃ s, ∃ h : ℕ, ev.step = .bridge s ev.child.filling.1 ∧ (w.frame.sideList s)[h]? = some u ∧ h + 2 < c.disk.filling.1 ∧
      ∃ m : ℤ, (c.disk.boundary.idxOf u : ℤ) = pos (targetAt x n) s h + m * c.disk.filling.1 := by
  have h0 := trace_len he
  obtain ⟨z, s, h, hz, -, hs, hcu, -, h1, -⟩ := kid_slot hc he hf hr hu
  obtain ⟨z₀, R, hz₀⟩ := rim_of hc h0
  have k1 := side_old hc h0 hl hw hz h1
  have k2 := side_old hc h0 (Nat.zero_le l') R.state hz h1
  have k3 := k2.2 (k2.1.1 (by rw [hz₀]; exact hcu))
  obtain ⟨p, h6, h7⟩ := R.side s h u k3
  have h8 : p = c.disk.boundary.idxOf u := by
    obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 h6
    rw [← q2, R.nodup.idxOf_getElem p q1]
  have h9 := (List.getElem?_eq_some_iff.1 k3).1
  have hper := R.per
  rw [rimLen_eq hc, sideLen_eq R.state, sideLen_eq R.state] at hper
  refine ⟨s, h, hs, k1.2 (k1.1.1 (kid_still hc he hf hr hu hl hw)), by cases s <;> omega, ?_⟩
  rw [h8, rimLen_eq hc] at h7
  rcases h7 with h7 | h7 | h7
  · exact ⟨0, by rw [h7]; ring⟩
  · exact ⟨1, by rw [h7]; ring⟩
  · exact ⟨-1, by rw [h7]; ring⟩

end
end CriticalFK.P1694
#print axioms CriticalFK.P1694.kid_place
#print axioms CriticalFK.P1694.kid_target
#print axioms CriticalFK.P1694.pointed_place
