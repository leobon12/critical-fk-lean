import CriticalFK.P612Mob
import CriticalFK.P612Marks

/-! P612: compact holes and conjugation of the closed-half-plane comparison. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S41 S49 Lib.N16_1Fin

theorem pt_mem_image (A : Set ℂ) (z : ℂ) : pt z ∈ pt '' A ↔ z ∈ A :=
  OnePoint.coe_injective.mem_set_image

theorem mob_preimage_hole {F : SphereMap} (h : Mob F) {K : Set ℂ} (hs : K ⊆ H) :
    F ⁻¹' (pt '' K) = pt '' mobHole F K := by
  ext z
  induction z using OnePoint.rec with
  | infty =>
      change F pole ∈ pt '' K ↔ pole ∈ pt '' mobHole F K
      rw [iff_false_intro (mob_pole_not_hole h hs)]
      simp only [false_iff]
      rintro ⟨w, _, he⟩; exact OnePoint.coe_ne_infty w he
  | coe z =>
      change z ∈ mobHole F K ↔ pt z ∈ pt '' mobHole F K
      exact OnePoint.coe_injective.mem_set_image.symm

theorem mob_preimage_outside {F : SphereMap} (h : Mob F) {K : Set ℂ} (hs : K ⊆ H) :
    F ⁻¹' (closure half \ (pt '' K)) = closure half \ (pt '' mobHole F K) := by
  rw [preimage_sdiff, mob_preimage_hole h hs]
  congr 1
  ext z
  exact mob_closed_iff h z

theorem mob_outside_bij {F : SphereMap} (h : Mob F) {K : Set ℂ} (hs : K ⊆ H) :
    BijOn F (closure half \ (pt '' mobHole F K)) (closure half \ (pt '' K)) := by
  rw [← mob_preimage_outside h hs]
  refine ⟨fun _ hz => hz, h.bij.1.injOn, ?_⟩
  intro z hz
  obtain ⟨w, rfl⟩ := h.bij.2 z
  exact ⟨w, hz, rfl⟩

theorem cap_bij {h k : HField} {K K' : Set ℂ} {φ : ℂ → ℂ}
    (M : OutsideMatch h k K K' φ) (Hh : FineLengths h) (Hk : FineLengths k)
    (hc : IsCompact K) (hs : K ⊆ H) (hc' : IsCompact K') (hs' : K' ⊆ H) :
    BijOn (atInfinity φ) (closure half \ (pt '' K)) (closure half \ (pt '' K')) := by
  rw [← compact_hole hc hs, ← compact_hole hc' hs']
  refine ⟨P439.cap_maps M (fine_of_fineLengths Hh) (fine_of_fineLengths Hk), ?_, ?_⟩
  · exact (P439.cap_left M (fun _ hz => P439.back_left M hz)).injOn
  · intro z hz
    induction z using OnePoint.rec with
    | infty =>
        refine ⟨pole, ⟨Lib.N1_1.pole_mem_closure_half, ?_⟩, rfl⟩
        rw [compact_hole hc hs]
        rintro ⟨w, _, he⟩; exact OnePoint.coe_ne_infty w he
    | coe z =>
        obtain ⟨w, hw, he⟩ := M.bij.surjOn ((P439.off_hole' M).1 hz)
        exact ⟨pt w, (P439.off_hole M).2 hw, congrArg pt he⟩

theorem cap_continuous {h k : HField} {K K' : Set ℂ} {φ : ℂ → ℂ}
    (M : OutsideMatch h k K K' φ) (Hh : FineLengths h) (Hk : FineLengths k)
    (hc : IsCompact K) (hs : K ⊆ H) :
    ContinuousOn (atInfinity φ) (closure half \ (pt '' K)) := by
  rw [← compact_hole hc hs]
  exact P439.cap_cont M (fine_of_fineLengths Hh) (fine_of_fineLengths Hk)

theorem pt_local_of_bij {F : SphereMap} {K K' : Set ℂ}
    (hF : BijOn F (closure half \ (pt '' K)) (closure half \ (pt '' K')))
    (hpole : F pole = pole) {z : ℂ} (hz : z ∈ closedH \ K) :
    pt (localCoord F z) = F (pt z) := by
  apply Lib.N4_5.pt_value'
  intro he
  have hp : pole ∈ closure half \ (pt '' K) :=
    ⟨Lib.N1_1.pole_mem_closure_half, by rintro ⟨w, _, hw⟩; exact OnePoint.coe_ne_infty w hw⟩
  have hz' : pt z ∈ closure half \ (pt '' K) :=
    ⟨P439.pt_closed.2 hz.1, by simpa only [pt_mem_image] using hz.2⟩
  exact OnePoint.coe_ne_infty z (hF.injOn hz' hp (he.trans hpole.symm))

theorem local_bij {F : SphereMap} {K K' : Set ℂ}
    (hF : BijOn F (closure half \ (pt '' K)) (closure half \ (pt '' K')))
    (hpole : F pole = pole) : BijOn (localCoord F) (closedH \ K) (closedH \ K') := by
  have mem (A : Set ℂ) (z : ℂ) : pt z ∈ closure half \ (pt '' A) ↔ z ∈ closedH \ A := by
    rw [Set.mem_sdiff, P439.pt_closed, pt_mem_image]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    apply (mem K' _).1
    rw [pt_local_of_bij hF hpole hz]
    exact hF.mapsTo ((mem K z).2 hz)
  · intro z hz w hw he
    apply OnePoint.coe_injective
    apply hF.injOn ((mem K z).2 hz) ((mem K w).2 hw)
    change F (pt z) = F (pt w)
    rw [← pt_local_of_bij hF hpole hz, ← pt_local_of_bij hF hpole hw, he]
  · intro z hz
    obtain ⟨w, hw, he⟩ := hF.surjOn ((mem K' z).2 hz)
    induction w using OnePoint.rec with
    | infty => exact (OnePoint.coe_ne_infty z (hpole ▸ he).symm).elim
    | coe w => exact ⟨w, (mem K w).1 hw, congrArg value he⟩

theorem local_continuous {F : SphereMap} {K K' : Set ℂ}
    (hF : BijOn F (closure half \ (pt '' K)) (closure half \ (pt '' K')))
    (hpole : F pole = pole) (hc : ContinuousOn F (closure half \ (pt '' K))) :
    ContinuousOn (localCoord F) (closedH \ K) := by
  intro z hz
  have hn : F (pt z) ≠ pole := by
    rw [← pt_local_of_bij hF hpole hz]
    exact OnePoint.coe_ne_infty _
  have hp : ContinuousWithinAt (fun w : ℂ => F (pt w)) (closedH \ K) z := by
    apply (hc (pt z) ⟨P439.pt_closed.2 hz.1, by
      simpa only [pt_mem_image] using hz.2⟩).comp
      OnePoint.continuous_coe.continuousWithinAt
    intro w hw
    exact ⟨P439.pt_closed.2 hw.1, by simpa only [pt_mem_image] using hw.2⟩
  exact (S16C7.value_cont hn).tendsto.comp hp

end CriticalFK.P612
