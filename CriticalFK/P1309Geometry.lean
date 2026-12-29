import CriticalFK.P1309Defs

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1309
open S10 P801 P1171 P1081 P1183 IGBlueprint.Lib.SphereTopology

theorem moved_ne (a : ℂ) (E : Window) {w : ℂ} (hw : w ≠ 0) :
    w ∈ points (moved a E) ↔ bk a w ∈ points E := by
  exact (mem_image_iff a hw (P1122.fill E)).trans P1122.pt_mem_fill

theorem moved_side (a : ℂ) {W : S10.Wall} (hW : W.Valid) (s : Side) :
    moved a (sideWindow W s) = sideWindow (mv a W) s := by
  apply TopologicalSpace.Opens.ext
  change points (moved a (sideWindow W s)) = points (sideWindow (mv a W) s)
  rw [P206.points_side, mv_side a hW, P1122.side_eq_fill hW s]
  rfl

theorem moved_bot (a : ℂ) : moved a ⊥ = ⊥ := by
  have hf : P1122.fill ⊥ = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro x hx
    have h := P1122.fill_subset_closure ⊥ hx
    simpa [onSphere, points] using h
  apply TopologicalSpace.Opens.ext
  simp [moved, hf]

theorem measurable_moved (a : ℂ) : Measurable (moved a) := by
  refine P201.meas_win_iff fun n => ?_
  let O : Set Sph := (toPole a).symm '' (pt '' points (P201.bl n))
  have ho : IsOpen O := (toPole a).symm.isOpenMap _
    (OnePoint.isOpenMap_coe _ (P201.bl n).isOpen)
  have h := P1122.hits_compl (W := id) measurable_id O ho
  have he : {E : Window | (points (P201.bl n)) ⊆ points (moved a E)} =
      {E : Window | ((P1122.fill E)ᶜ ∩ O).Nonempty}ᶜ := by
    ext E
    constructor
    · intro h ⟨x, hx, y, ⟨z, hz, hy⟩, hxy⟩
      subst y
      subst x
      obtain ⟨u, hu, he⟩ := h hz
      exact hx (by rw [← he, Homeomorph.symm_apply_apply]; exact hu)
    · intro h z hz
      have hx : (toPole a).symm (pt z) ∈ P1122.fill E := by
        by_contra hx
        exact h ⟨_, hx, pt z, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, hx, (toPole a).apply_symm_apply _⟩
  change MeasurableSet {E : Window | points (P201.bl n) ⊆ points (moved a E)}
  rw [he]
  exact h.compl

theorem moved_shape (D : SphereSample) {a : ℂ}
    (ha : pt a ∉ closure (D.wall.side D.side)) {E : Window}
    (hE : CellShape D.wall D.side E) :
    cellMoved D a E = moved a E ∧
      ((points (moved a E)).Nonempty →
        IsConnected (points (moved a E)) ∧ IsSimplyConnected (points (moved a E))) := by
  rcases hE with rfl | ⟨W, s, hW, _, hsub, rfl⟩
  · rw [cellMoved, moved_bot]
    exact ⟨inf_of_le_left bot_le, fun h => (not_nonempty_empty h).elim⟩
  · have haW : pt a ∉ closure (W.side s) := fun h => ha (closure_mono hsub h)
    have hb := mv_bounded hW haW
    have hle : sideWindow (mv a W) s ≤ sideWindow (mv a D.wall) D.side := by
      intro z hz
      change z ∈ points (sideWindow (mv a W) s) at hz
      change z ∈ points (sideWindow (mv a D.wall) D.side)
      rw [P206.points_side, mv_side a hW] at hz
      rw [P206.points_side, mv_side a D.valid]
      exact image_mono hsub hz
    rw [cellMoved, moved_side a hW]
    exact ⟨inf_of_le_left hle, fun _ => ⟨P724.connected_of_disk hb, P1132.simply hb.1⟩⟩

end CriticalFK.P1309
