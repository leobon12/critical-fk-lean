import CriticalFK.P1291Entry
import CriticalFK.P1291Frame
import CriticalFK.P872Disk
import CriticalFK.P656Unroot

/-! P1291: a caller stopped after some steps, with its survivor rooted at the active slot, goes on
with the remaining steps of the same route. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1291
open I01 S03 S08 S48 P656

variable {k : ℕ} {x : FiniteSample k}

theorem reroot_symm {E F : Filling} {i : ℕ} {r : DiskDart E.2 ≃ DiskDart F.2}
    (h : IsReroot E F i r) : ∃ j, IsReroot F E j r.symm := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨F.1 - i % F.1, h1.symm, fun a => ?_, fun a => ?_, fun a => ?_, fun m hm => ?_⟩
  · rw [Equiv.symm_apply_eq, h2, Equiv.apply_symm_apply]
  · rw [Equiv.symm_apply_eq, h3, Equiv.apply_symm_apply]
  · rw [h4, Equiv.apply_symm_apply]
  · have hp : 0 < F.1 := by omega
    have hi := Nat.mod_lt i hp
    have hj := Nat.mod_lt (m + (F.1 - i % F.1)) hp
    have hh := h5 ((m + (F.1 - i % F.1)) % F.1) (by rw [h1]; exact hj)
    have e : ((m + (F.1 - i % F.1)) % F.1 + i) % F.1 = m := by
      rw [Nat.mod_add_mod, Nat.add_mod, Nat.add_mod m, Nat.mod_eq_of_lt hm]
      rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod, Nat.mod_add_mod]
      rw [show F.1 - i % F.1 + i % F.1 = F.1 by omega, Nat.mod_self, Nat.add_zero,
        Nat.mod_eq_of_lt hm]
    rw [e] at hh
    rw [show (m + (F.1 - i % F.1)) % E.1 = (m + (F.1 - i % F.1)) % F.1 by rw [h1], ← hh,
      Option.map_map]
    simp

section event
variable {z : PeelState (ST1.representative x.1.1)} {E : Filling}
  {r : DiskDart E.2 ≃ DiskDart z.disk.filling.2}

theorem rooted_valid (hz : z.Valid) (hr : Rooted z E r) :
    PeelState.Valid ⟨atRoot z.disk E r, z.frame⟩ := by
  refine ⟨hz.1.comp r.injective, hz.2.1, ?_⟩
  obtain ⟨j, hj⟩ := hz.2.2
  have h1 := hr.rim hz
  refine ⟨z.frame.left.length + 2, ?_⟩
  show _ = (atRoot z.disk E r).boundary.rotate _
  rw [h1, slots_reverse, List.rotate_eq_drop_append_take (by simp [frameRim])]
  simp [frameRim, List.take_append, List.drop_append, List.take_of_length_le, List.drop_eq_nil_of_le]

theorem rooted_event (hz : z.Valid) (hr : Rooted z E r) :
    IsPeelEvent x ⟨atRoot z.disk E r, z.frame⟩ = IsPeelEvent x z := by
  funext a
  obtain ⟨i, hi⟩ := hr.1
  refine propext ⟨event_unroot hz hi, fun h => ?_⟩
  obtain ⟨j, hj⟩ := reroot_symm hi
  refine event_unroot (z := ⟨atRoot z.disk E r, z.frame⟩) (E := z.disk.filling) (r := r.symm)
    (rooted_valid hz hr) hj ?_
  have e : atRoot (atRoot z.disk E r) z.disk.filling r.symm = z.disk := by
    unfold atRoot
    congr 1
    funext a
    exact congrArg z.disk.dart (r.apply_symm_apply a)
  show IsPeelEvent x ⟨atRoot (atRoot z.disk E r) z.disk.filling r.symm, z.frame⟩ a
  rw [e]
  exact h

theorem rooted_trace (hz : z.Valid) (hr : Rooted z E r) (fuel : ℕ) :
    peelTrace x fuel ⟨atRoot z.disk E r, z.frame⟩ = peelTrace x fuel z := by
  have h : nextPeel x ⟨atRoot z.disk E r, z.frame⟩ = nextPeel x z := by
    unfold nextPeel
    rw [rooted_event hz hr]
  cases fuel with
  | zero => rfl
  | succ n => simp only [peelTrace, h]
end event

/-- The rerooted disk exists. -/
theorem rerootAt_root {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) {i : ℕ}
    (hi : i < D.filling.1) : ∃ E r, D.rerootAt i = atRoot D E r ∧ IsReroot E D.filling i r := by
  have hp : 0 < D.filling.1 := by omega
  have hit : ∀ {u}, boundaryDart D.filling.2 i = some u → ∀ j,
      boundaryDart D.filling.2 (j + i) = some ((diskNext D.filling.2)^[j] u) := by
    intro u hu j
    induction j with
    | zero => rw [Nat.zero_add]; exact hu
    | succ j ih =>
      rw [show j + 1 + i = j + i + 1 by omega, (P160.boundary_some ih).2, Function.iterate_succ_apply']
  have hex : ∃ (E : Disk D.filling.1) (e : DiskDart E ≃ DiskDart D.filling.2),
      ∃ r, boundaryDart D.filling.2 i = some r ∧
      (∀ a, e (diskFlip E a) = diskFlip D.filling.2 (e a)) ∧
      (∀ a, e (diskNext E a) = diskNext D.filling.2 (e a)) ∧
      (∀ a, diskCrossed E a ↔ diskCrossed D.filling.2 (e a)) ∧
      ∀ j < D.filling.1, (boundaryDart E j).map e = some ((diskNext D.filling.2)^[j] r) := by
    obtain ⟨⟨n, E⟩, r, h1, h2, h3, h4, h5⟩ := P480.rer_exists i D.filling
    dsimp only at h1
    subst h1
    obtain ⟨u, hu⟩ := P487.bd_exists D.filling.2 hp i
    exact ⟨E, r, u, hu, h2, h3, h4, fun j hj => (h5 j hj).trans (by
      rw [P160.boundary_mod, hit hu])⟩
  refine ⟨⟨D.filling.1, hex.choose⟩, hex.choose_spec.choose, ?_, ?_⟩
  · unfold EmbeddedDisk.rerootAt
    rw [dite_eq_left hex]
    rfl
  · obtain ⟨u, hu, hf, hn, hc, hb⟩ := hex.choose_spec.choose_spec
    exact ⟨rfl, hf, hn, hc, fun j hj => (hb j hj).trans (by rw [P160.boundary_mod, hit hu])⟩

theorem rerooted_active {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) {v : ℕ}
    (hm : v ∈ D.boundary) : ∃ E r, D.rerootAt (D.boundary.idxOf v) = atRoot D E r ∧
      IsReroot E D.filling (D.boundary.idxOf v) r ∧ (atRoot D E r).boundary[0]? = some v := by
  have hi := List.idxOf_lt_length_iff.2 hm
  have hp : 0 < D.boundary.length := by omega
  obtain ⟨E, r, h1, h2⟩ := rerootAt_root D (by rwa [boundary_length] at hi)
  refine ⟨E, r, h1, h2, ?_⟩
  rw [atRoot_boundary _ h2, List.getElem?_rotate hp, Nat.zero_add, Nat.mod_eq_of_lt hi,
    List.getElem?_idxOf hm]

/-- The survivor with its root at the active slot. -/
theorem pointed_root {z : PeelState (ST1.representative x.1.1)} (hz : z.Valid) :
    ∃ E r, z.pointedDisk = atRoot z.disk E r ∧ Rooted z E r := by
  have hm : z.frame.active ∈ z.disk.boundary := by
    obtain ⟨i, hi⟩ := valid_frameRim hz
    rw [← List.mem_rotate (n := i), hi]
    simp [frameRim]
  obtain ⟨E, r, h1, h2, h3⟩ := rerooted_active z.disk hm
  exact ⟨E, r, h1, ⟨_, h2⟩, h3⟩

end CriticalFK.P1291
