import CriticalFK.P612Shift
import CriticalFK.P612Loops

/-! P612: decorations under translation of the half-plane chart. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S41 S49 ST3

theorem flat_atInfinity_image (f : ℂ → ℂ) (A : Set Sph) :
    flat (atInfinity f '' A) = f '' flat A := by
  ext z
  constructor
  · rintro ⟨w, hw, he⟩
    induction w using OnePoint.rec with
    | infty => exact (OnePoint.coe_ne_infty z he.symm).elim
    | coe w => exact ⟨w, hw, OnePoint.coe_injective he⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨pt w, hw, rfl⟩

theorem loopsBy_translation {Γ Δ : LoopCollection} {c : ℝ}
    (Hc : LoopsBy (translate (c : ℂ)) univ univ Γ Δ) :
    ∃ e : Occurrence Δ ≃ Occurrence Γ, ∀ i,
      flat (occurrenceLoop (e i)).trace = (fun z : ℂ => z + c) '' flat (occurrenceLoop i).trace := by
  obtain ⟨e, he⟩ := Hc
  let E : {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ univ} ≃ Occurrence Γ :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, subset_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨e.trans E, fun i => ?_⟩
  change flat (occurrenceLoop (e i).1).trace = _
  rw [(he i).2.2]
  exact flat_atInfinity_image _ _

theorem shifted_clear {Γ Δ : LoopCollection} {c : ℝ} {K : Set ℂ}
    (Hc : LoopsBy (translate (c : ℂ)) univ univ Γ Δ) (H : Clear Γ K) :
    Clear Δ (shiftHole c K) := by
  obtain ⟨e, he⟩ := loopsBy_translation Hc
  intro i
  rcases H (e i) with hi | hi
  · left
    intro z hz
    exact (shift_outside c K z).1 (hi (he i ▸ mem_image_of_mem _ hz))
  · right
    intro z hz
    exact hi (he i ▸ mem_image_of_mem _ hz)

theorem shifted_loops {x y x' y' : Decor} {K K' : Set ℂ} {ξ ξ' : ℂ} {φ : ℂ → ℂ}
    (H : DMatch x y K K' ξ ξ' φ) (c d : ℝ)
    (Hx : LoopsBy (translate (c : ℂ)) univ univ x.2 x'.2)
    (Hy : LoopsBy (translate (d : ℂ)) univ univ y.2 y'.2) :
    ∃ e : {i : Occurrence x'.2 // flat (occurrenceLoop i).trace ⊆ closedH \ shiftHole c K} ≃
      {i : Occurrence y'.2 // flat (occurrenceLoop i).trace ⊆ closedH \ shiftHole d K'},
      ∀ i, flat (occurrenceLoop (e i).1).trace = shiftMap c d φ '' flat (occurrenceLoop i.1).trace := by
  obtain ⟨ex, hex⟩ := loopsBy_translation Hx
  obtain ⟨ey, hey⟩ := loopsBy_translation Hy
  obtain ⟨e, he⟩ := H.loops
  have eqv {Γ Δ : LoopCollection} {a : ℝ} {A : Set ℂ}
      (E : Occurrence Δ ≃ Occurrence Γ)
      (hE : ∀ i, flat (occurrenceLoop (E i)).trace =
        (fun z : ℂ => z + a) '' flat (occurrenceLoop i).trace) (i : Occurrence Δ) :
      (flat (occurrenceLoop i).trace ⊆ closedH \ shiftHole a A) ↔
      (flat (occurrenceLoop (E i)).trace ⊆ closedH \ A) := by
    rw [hE i, image_subset_iff]
    exact forall_congr' fun z => imp_congr_right fun _ => (shift_outside a A z).symm
  let ex' : {i : Occurrence x'.2 // flat (occurrenceLoop i).trace ⊆ closedH \ shiftHole c K} ≃
      {i : Occurrence x.2 // flat (occurrenceLoop i).trace ⊆ closedH \ K} :=
    ex.subtypeEquiv (eqv (A := K) ex hex)
  let ey' : {i : Occurrence y'.2 // flat (occurrenceLoop i).trace ⊆ closedH \ shiftHole d K'} ≃
      {i : Occurrence y.2 // flat (occurrenceLoop i).trace ⊆ closedH \ K'} :=
    ey.subtypeEquiv (eqv (A := K') ey hey)
  let E := ex'.trans (e.trans ey'.symm)
  refine ⟨E, fun i => ?_⟩
  have hei : ey (E i).1 = (e (ex' i)).1 :=
    congrArg Subtype.val (ey'.apply_symm_apply (e (ex' i)))
  have him : (fun z : ℂ => z + d) '' flat (occurrenceLoop (E i).1).trace =
      (fun z : ℂ => z + d) '' (shiftMap c d φ '' flat (occurrenceLoop i.1).trace) := by
    rw [← hey, hei, he]
    change φ '' flat (occurrenceLoop (ex i.1)).trace = _
    rw [hex]
    rw [image_image, image_image]
    congr 1
    funext z
    exact (sub_add_cancel (φ (z + c)) (d : ℂ)).symm
  exact (Function.Injective.image_injective (fun _ _ he => add_right_cancel he)) him

end CriticalFK.P612
