import CriticalFK.P612SphereLoops
import CriticalFK.P612EndCap

/-! P612: loop correspondence after moving the closing mark. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S41 S49 ST3 Lib.N16_1Fin

theorem flat_sphere_image {F : SphereMap} {f : ℂ → ℂ} {A : Set Sph}
    (hp : F pole = pole) (hf : ∀ z ∈ flat A, pt (f z) = F (pt z)) :
    flat (F '' A) = f '' flat A := by
  ext z
  constructor
  · rintro ⟨w, hw, he⟩
    induction w using OnePoint.rec with
    | infty => exact (OnePoint.coe_ne_infty z (he.symm.trans hp)).elim
    | coe w => exact ⟨w, hw, OnePoint.coe_injective ((hf w hw).trans he)⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨pt w, hw, (hf w hw).symm⟩

theorem end_loops {x y x' y' : Decor} {K K' : Set ℂ} {ξ ξ' : ℂ} {φ : ℂ → ℂ}
    (M : DMatch x y K K' ξ ξ' φ) (Hh : FineLengths x.1) (Hk : FineLengths y.1)
    (hc : IsCompact K) (hs : K ⊆ H) (hc' : IsCompact K') (hs' : K' ⊆ H)
    (c d : ℝ) (hp : endSphere c d φ pole = pole)
    (Hx : LoopsBy (endMap c) univ univ x.2 x'.2)
    (Hy : LoopsBy (endMap d) univ univ y.2 y'.2) :
    ∃ e : {i : Occurrence x'.2 // flat (occurrenceLoop i).trace ⊆ closedH \ mobHole (endMap c) K} ≃
      {i : Occurrence y'.2 // flat (occurrenceLoop i).trace ⊆ closedH \ mobHole (endMap d) K'},
      ∀ i, flat (occurrenceLoop (e i).1).trace =
        localCoord (endSphere c d φ) '' flat (occurrenceLoop i.1).trace := by
  obtain ⟨ex, hex⟩ := loopsBy_equiv Hx
  obtain ⟨ey, hey⟩ := loopsBy_equiv Hy
  obtain ⟨e, he⟩ := M.loops
  have eqv {Γ Δ : LoopCollection} {F : SphereMap} {A : Set ℂ}
      (hF : Mob F) (hA : A ⊆ H) (E : Occurrence Δ ≃ Occurrence Γ)
      (hE : ∀ i, (occurrenceLoop (E i)).trace = F '' (occurrenceLoop i).trace)
      (i : Occurrence Δ) :
      (flat (occurrenceLoop i).trace ⊆ closedH \ mobHole F A) ↔
      (flat (occurrenceLoop (E i)).trace ⊆ closedH \ A) := by
    rw [flat_outside_iff, flat_outside_iff, hE, image_subset_iff,
      mob_preimage_outside hF hA]
  let ex' : {i : Occurrence x'.2 // flat (occurrenceLoop i).trace ⊆ closedH \ mobHole (endMap c) K} ≃
      {i : Occurrence x.2 // flat (occurrenceLoop i).trace ⊆ closedH \ K} :=
    ex.subtypeEquiv (eqv (endMap_mob c) hs ex hex)
  let ey' : {i : Occurrence y'.2 // flat (occurrenceLoop i).trace ⊆ closedH \ mobHole (endMap d) K'} ≃
      {i : Occurrence y.2 // flat (occurrenceLoop i).trace ⊆ closedH \ K'} :=
    ey.subtypeEquiv (eqv (endMap_mob d) hs' ey hey)
  let E := ex'.trans (e.trans ey'.symm)
  refine ⟨E, fun i => ?_⟩
  have hei : ey (E i).1 = (e (ex' i)).1 :=
    congrArg Subtype.val (ey'.apply_symm_apply (e (ex' i)))
  have him : endMap d '' (occurrenceLoop (E i).1).trace =
      atInfinity φ '' (endMap c '' (occurrenceLoop i.1).trace) := by
    rw [← hey, hei, cap_loop_trace M Hh Hk hc hs (ex' i).2 (he (ex' i))]
    change atInfinity φ '' (occurrenceLoop (ex i.1)).trace = _
    rw [hex]
  have him' := congrArg (fun A : Set Sph => endMap (-d) '' A) him
  have hcancel : (fun z => endMap (-d) (endMap d z)) = id := funext (endMap_cancel d)
  rw [image_image, hcancel, image_id, image_image, image_image] at him'
  change (occurrenceLoop (E i).1).trace = endSphere c d φ '' (occurrenceLoop i.1).trace at him'
  rw [him']
  exact flat_sphere_image hp (fun z hz =>
    pt_local_of_bij (endSphere_bij M.surf Hh Hk hc hs hc' hs' c d) hp (i.2 hz))

end CriticalFK.P612
