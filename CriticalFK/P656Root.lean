import CriticalFK.P656Frame

/-! P656: move a finite peel state to the root used by `S48.Attach`. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48

variable {n : ℕ+} {M : ST1.Decorated n}

def atRoot (D : EmbeddedDisk M) (E : Filling)
    (r : DiskDart E.2 ≃ DiskDart D.filling.2) : EmbeddedDisk M :=
  ⟨E, D.dart ∘ r, D.anchor, D.blue⟩

theorem boundary_get_eq (D : EmbeddedDisk M) {i : ℕ} (hi : i < D.filling.1)
    {d : DiskDart D.filling.2} (hd : boundaryDart D.filling.2 i = some d) :
    D.boundary[i]? = some (sideNumber (D.dart d)) := by
  rw [boundary_get D hi]
  have h := (slotDart_spec D (by omega) i).symm.trans hd
  rw [Option.some.inj h]

theorem atRoot_boundary (D : EmbeddedDisk M) {E : Filling} {i : ℕ}
    {r : DiskDart E.2 ≃ DiskDart D.filling.2} (hr : S48.IsReroot E D.filling i r) :
    (atRoot D E r).boundary = D.boundary.rotate i := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < E.1
  · have hD : j < D.boundary.length := by rw [boundary_length, ← hr.1]; exact hj
    obtain ⟨a, ha⟩ := P487.bd_exists E.2 (by omega) j
    have hb := hr.2.2.2.2 j hj
    rw [ha] at hb
    rw [boundary_get_eq _ hj ha, List.getElem?_rotate hD, boundary_length,
      boundary_get_eq _ (Nat.mod_lt _ (by have := hr.1; omega)) hb.symm]
    rfl
  · rw [List.getElem?_eq_none (by rw [boundary_length]; exact Nat.le_of_not_gt hj),
      List.getElem?_eq_none (by rw [List.length_rotate, boundary_length, ← hr.1]; omega)]

theorem rotate_eq_of_first {l : List ℕ} (hl : l.Nodup) {i j : ℕ}
    (hp : 0 < l.length) (h : (l.rotate i)[0]? = (l.rotate j)[0]?) :
    l.rotate i = l.rotate j := by
  rw [List.getElem?_rotate hp, List.getElem?_rotate hp, Nat.zero_add, Nat.zero_add] at h
  have hi := Nat.mod_lt i hp
  have hj := Nat.mod_lt j hp
  have he : i % l.length = j % l.length := by
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.some.injEq, hl.getElem_inj_iff] using h
  rw [← List.rotate_mod l i, ← List.rotate_mod l j, he]

/-- A rooted filling, with its root at the active occurrence of the frame. -/
def Rooted (z : PeelState M) (E : Filling)
    (r : DiskDart E.2 ≃ DiskDart z.disk.filling.2) : Prop :=
  (∃ i, S48.IsReroot E z.disk.filling i r) ∧
  (atRoot z.disk E r).boundary[0]? = some z.frame.active

theorem Rooted.rim {z : PeelState M} {E : Filling} {r}
    (hz : z.Valid) (hr : Rooted z E r) :
    (atRoot z.disk E r).boundary = frameRim z.frame := by
  obtain ⟨i, hi⟩ := hr.1
  obtain ⟨j, hj⟩ := valid_frameRim hz
  rw [atRoot_boundary _ hi]
  rw [← hj]
  apply rotate_eq_of_first (boundary_nodup _ hz.1)
  · rw [boundary_length, valid_perimeter hz]
    simp [SideLengths.perimeter]
  · rw [hj, ← atRoot_boundary _ hi, hr.2]
    rfl

theorem Rooted.per {z : PeelState M} {E : Filling} {r}
    (hr : Rooted z E r) : E.1 = z.disk.filling.1 := hr.1.choose_spec.1

theorem Rooted.join {z : PeelState M} {E : Filling} {r} (hr : Rooted z E r)
    {α : Type} {flip next : α → α} {crossed : α → Prop} {root : α}
    {e : α ≃ DiskDart z.disk.filling.2}
    (hz : Function.Injective z.disk.dart) (h : ActiveModel z flip next crossed root e) :
    IsJoin E flip next crossed root (e.trans r.symm) := by
  obtain ⟨i, hi⟩ := hr.1
  have hp : 0 < E.1 := by
    have hl := List.length_pos_of_mem (List.mem_of_getElem? hr.2)
    rwa [boundary_length] at hl
  obtain ⟨a, ha⟩ := P487.bd_exists E.2 hp 0
  have he : r a = e root := by
    have h1 := boundary_get_eq (atRoot z.disk E r) hp ha
    rw [hr.2] at h1
    exact hz (sideNumber_injective ((Option.some.inj h1).symm.trans h.2.2.2.symm))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    apply r.injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, hi.2.1]
    exact h.1 a
  · intro a
    apply r.injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, hi.2.2.1]
    exact h.2.1 a
  · intro a
    exact (h.2.2.1 a).trans (by simpa using (hi.2.2.2.1 (r.symm (e a))).symm)
  · intro m _
    have hs : Function.Semiconj (e.trans r.symm) next (diskNext E.2) := fun a => by
      apply r.injective
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply, hi.2.2.1]
      exact h.2.1 a
    have h0 : (e.trans r.symm) root = a := by
      simp only [Equiv.trans_apply, Equiv.symm_apply_eq]
      exact he.symm
    rw [(hs.iterate_right m).eq root, h0]
    simpa only [Nat.zero_add] using P487.bd_iter E.2 ha m

end CriticalFK.P656
