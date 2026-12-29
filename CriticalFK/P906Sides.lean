import CriticalFK.P906Plan

/-! P906: side selection is unchanged by deleting the avoided marks. -/
set_option autoImplicit false
noncomputable section
open Set Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P906
open S49 ST3 P622

theorem dilation_pole (v : ValidInput) : v.M pole = pole := by
  have h : v.M.symm pole = pole := by
    cases he : v.M.symm pole using OnePoint.rec with
    | infty => rfl
    | coe z =>
      have h' := congrArg v.M he
      rw [v.M.apply_symm_apply] at h'
      change pole = v.M (pt z) at h'
      rw [v.dilation] at h'
      exact False.elim (OnePoint.infty_ne_coe _ h')
  calc
    v.M pole = v.M (v.M.symm pole) := congrArg v.M h.symm
    _ = pole := v.M.apply_symm_apply pole

theorem same_sides (v : ValidInput) (s : Bool) :
    S08.sideDomain v.r.1.2 s = v.M '' S08.sideDomain v.L s := by
  have hp : pole ∉ v.L.trace := by
    intro h
    apply old_loop_avoids_pole v
    rw [v.seen.2]
    exact ⟨pole, h, dilation_pole v⟩
  have ho : v.M '' outer v.L = outer v.r.1.2 := by
    unfold outer
    rw [v.M.image_connectedComponentIn hp, v.M.image_compl, ← v.seen.2,
      dilation_pole v]
  cases s
  · change (v.r.1.2.trace ∪ outer v.r.1.2)ᶜ =
      v.M '' (v.L.trace ∪ outer v.L)ᶜ
    rw [v.M.image_compl, image_union, ← v.seen.2, ho]
  · exact ho.symm

theorem punctured_sides (v : ValidInput) (i : Occurrence v.r.1.1.2) :
    ((occurrenceLoop i).trace ⊆ S08.sideDomain v.r.1.2 false ↔
      (occurrenceLoop i).trace ⊆ pt '' inside v.r.1.2) ∧
    ((occurrenceLoop i).trace ⊆ S08.sideDomain v.r.1.2 true ↔
      (occurrenceLoop i).trace ⊆ pt '' outside deletedPlane v.r.1.2) := by
  have hd : points deletedPlane = ({0} : Set ℂ)ᶜ :=
    isOpen_compl_singleton.interior_eq
  constructor
  · constructor
    · intro h z hz
      obtain ⟨w, hw, rfl⟩ := v.avoidsMark i hz
      exact ⟨w, ⟨h hz, hw⟩, rfl⟩
    · intro h z hz
      obtain ⟨w, hw, rfl⟩ := h hz
      exact hw.1
  · constructor
    · intro h z hz
      obtain ⟨w, hw, rfl⟩ := v.avoidsMark i hz
      exact ⟨w, ⟨hd.symm ▸ hw, h hz⟩, rfl⟩
    · intro h z hz
      obtain ⟨w, hw, rfl⟩ := h hz
      exact hw.2

theorem sidePredicates_of : SidePredicates := by
  intro v b hb i
  have he (s : Bool) : (occurrenceLoop i).trace ⊆ S08.sideDomain v.L s ↔
      (occurrenceLoop (b i)).trace ⊆ S08.sideDomain v.r.1.2 s := by
    rw [hb, same_sides, image_subset_image_iff v.M.injective]
  exact ⟨(he false).trans (punctured_sides v (b i)).1,
    (he true).trans (punctured_sides v (b i)).2⟩

#print axioms sidePredicates_of
end CriticalFK.P906
