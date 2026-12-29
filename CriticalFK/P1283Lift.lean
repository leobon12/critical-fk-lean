import CriticalFK.P1283Plan
import CriticalFK.P490Disk

/-! Transport of rooted disk models and their point anchors. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1283
open I01 S03 P506

theorem rootState_active {n : ℕ+} {M : ST1.Decorated n}
    (T : EmbeddedDisk M) {a : DiskDart T.filling.2}
    (ha : boundaryDart T.filling.2 0 = some a) :
    T.rootState.frame.active = sideNumber (T.dart a) := by
  have hp := P490.pos_of_dart a
  obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  simp [EmbeddedDisk.rootState, EmbeddedDisk.boundary, hp, List.range_succ_eq_map, ha]

theorem active_inverse {n : ℕ+} {M : ST1.Decorated n}
    (T : EmbeddedDisk M) {α : Type} (f g : α → α) (P : α → Prop) (r : α)
    (e : DiskDart T.filling.2 ≃ α)
    (hf : ∀ a, e (diskFlip T.filling.2 a) = f (e a))
    (hg : ∀ a, e (diskNext T.filling.2 a) = g (e a))
    (hc : ∀ a, diskCrossed T.filling.2 a ↔ P (e a))
    (hr : (boundaryDart T.filling.2 0).map e = some r) :
    ActiveModel T.rootState f g P r e.symm := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    change e.symm (f a) = diskFlip T.filling.2 (e.symm a)
    apply e.injective
    simp only [Equiv.apply_symm_apply, hf]
  · intro a
    change e.symm (g a) = diskNext T.filling.2 (e.symm a)
    apply e.injective
    simp only [Equiv.apply_symm_apply, hg]
  · intro a
    exact (hc (e.symm a)).trans (by simp) |>.symm
  · obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hr
    change sideNumber (T.dart (e.symm r)) = T.rootState.frame.active
    rw [← he, Equiv.symm_apply_apply, rootState_active T ha]

theorem boundary_anchor {n : ℕ+} {M : ST1.Decorated n}
    (T : EmbeddedDisk M) (hT : DiskGeometry T) {a : DiskDart T.filling.2}
    (ha : boundaryDart T.filling.2 0 = some a) :
    ∃ t : ST1.Flag n, ST1.flagInclusion M.1.val t
      (ST1.triangleCorner (if T.blue then 0 else 2)) = sideOrigin M (T.dart a) := by
  obtain ⟨q,hq,hcolour⟩ := hT.colour 0 a ha
  refine ⟨seam M (triangleFlag M q),?_⟩
  rw [hq]
  simp only [sideOrigin]
  rw [hcolour]
  cases T.blue <;> rfl

theorem rerootLifting_of : RerootLifting := by
  intro n M q E E' i g e b hr hg
  by_cases hq : q = 0
  · have hEE' : E = E' := by simpa only [IsReroot,hq,ite_true] using hr
    subst E'
    exact ⟨g,hg,rfl,rfl,rfl,by simp only [hq,ite_true]⟩
  · obtain ⟨r,hr,φ,hf,hn,hc,h0,_⟩ := (ite_eq_right hq).mp hr
    exact ⟨g ∘ φ,hg.comp φ.injective,rfl,rfl,rfl,
      by simpa only [hq,ite_false] using
        (show ∃ r', ∃ φ' : DiskDart E' ≃ DiskDart E, boundaryDart E i = some r' ∧
          (boundaryDart E' 0).map φ' = some r' ∧
          (∀ a, φ' (diskFlip E' a) = diskFlip E (φ' a)) ∧
          (∀ a, φ' (diskNext E' a) = diskNext E (φ' a)) ∧
          (∀ a, diskCrossed E' a ↔ diskCrossed E (φ' a)) ∧
          ∀ a, (g ∘ φ) a = g (φ' a) from ⟨r,φ,hr,h0,hf,hn,hc,fun _ => rfl⟩)⟩

end CriticalFK.P1283
