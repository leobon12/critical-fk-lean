import CriticalFK.P616Defs
import CriticalFK.P626InverseGeometry

/-! P936: the two sides of a loop after `z ↦ c z`, and the inside of a loop in a round disk. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P936
open S49 ST3 P616 Lib.SphereTopology

/-- `turn c` is a homeomorphism of the sphere. -/
def turnHomeo (c : ℂ) (hc : c ≠ 0) : Sph ≃ₜ Sph := (Homeomorph.mulLeft₀ c hc).onePointCongr

theorem turnHomeo_pt {c : ℂ} (hc : c ≠ 0) (z : ℂ) : turnHomeo c hc (pt z) = pt (c * z) := rfl
theorem turnHomeo_pole {c : ℂ} (hc : c ≠ 0) : turnHomeo c hc pole = pole := rfl

theorem turn_eq {c : ℂ} (hc : c ≠ 0) : (turn c : Sph → Sph) = turnHomeo c hc := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => rfl

theorem mem_turn {c : ℂ} (hc : c ≠ 0) (A : Set Sph) (z : ℂ) :
    pt (c * z) ∈ turnHomeo c hc '' A ↔ pt z ∈ A := by
  rw [← turnHomeo_pt hc]
  exact (turnHomeo c hc).injective.mem_set_image

/-- Both sides of the turned loop. -/
theorem turn_sides {L M : Loop} {c : ℂ} (hc : c ≠ 0) (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (hM : M.trace = turn c '' L.trace) :
    outer M = turnHomeo c hc '' outer L ∧ loopInterior M = turnHomeo c hc '' loopInterior L := by
  rw [turn_eq hc] at hM
  have H := (P612.twoSides_loop hs hp).image (turnHomeo c hc)
  have hz : pole ∈ turnHomeo c hc '' outer L := ⟨pole, mem_connectedComponentIn hp, turnHomeo_pole hc⟩
  have he : outer M = turnHomeo c hc '' outer L := by
    rw [outer, hM]
    exact H.symm.compA hz
  refine ⟨he, ?_⟩
  change (M.trace ∪ outer M)ᶜ = _
  rw [he, hM, ← image_union, ← image_compl_eq (turnHomeo c hc).bijective]
  rfl

theorem turn_flat {L M : Loop} {c : ℂ} (hc : c ≠ 0) (hM : M.trace = turn c '' L.trace) (z : ℂ) :
    c * z ∈ flat M.trace ↔ z ∈ flat L.trace := by
  change pt (c * z) ∈ M.trace ↔ _
  rw [hM, turn_eq hc, mem_turn hc]; rfl

theorem turn_inside {L M : Loop} {c : ℂ} (hc : c ≠ 0) (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (hM : M.trace = turn c '' L.trace) (z : ℂ) : c * z ∈ inside M ↔ z ∈ inside L := by
  change (pt (c * z) ∈ loopInterior M ∧ c * z ≠ 0) ↔ (pt z ∈ loopInterior L ∧ z ≠ 0)
  rw [(turn_sides hc hs hp hM).2, mem_turn hc]
  simp [hc]

theorem turn_outside {L M : Loop} {c : ℂ} (hc : c ≠ 0) (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (hM : M.trace = turn c '' L.trace) {z : ℂ} (hz : c * z ∈ outside pWin M) : z ∈ outside deletedPlane L := by
  obtain ⟨h1, h2⟩ := hz
  rw [P615.points_ringWin, P615.ring_zero] at h1
  refine ⟨?_, ?_⟩
  · rw [P626.points_deleted]
    intro h
    exact h1.2 (by rw [show z = 0 from h, mul_zero]; rfl)
  · change pt (c * z) ∈ outer M at h2
    rwa [(turn_sides hc hs hp hM).1, mem_turn hc] at h2

/-- A loop in the disk of radius `R` has its inside there. -/
theorem inside_disk {L : Loop} {R : ℝ} (hR : 0 < R) (hL : L.trace ⊆ S43.disk R) : inside L ⊆ ball 0 R := by
  have hA : IsPreconnected (invertHomeo '' (pt '' closedBall (0 : ℂ) R⁻¹)) :=
    (((convex_closedBall (0 : ℂ) R⁻¹).isPreconnected.image _ OnePoint.continuous_coe.continuousOn).image _
      invertHomeo.continuous.continuousOn)
  have hpA : pole ∈ invertHomeo '' (pt '' closedBall (0 : ℂ) R⁻¹) :=
    ⟨pt 0, mem_image_of_mem _ (mem_closedBall_self (inv_nonneg.2 hR.le)), invert_pt_zero⟩
  have hd : invertHomeo '' (pt '' closedBall (0 : ℂ) R⁻¹) ⊆ L.traceᶜ := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ht
    obtain ⟨w, hw, he⟩ := hL ht
    by_cases h0 : z = 0
    · rw [h0] at he
      exact OnePoint.coe_ne_infty w (he.trans invert_pt_zero)
    · have he' : w = z⁻¹ := OnePoint.coe_injective (he.trans (invert_pt_of_ne h0))
      rw [he', mem_ball_zero_iff, norm_inv] at hw
      rw [mem_closedBall_zero_iff] at hz
      exact absurd hw (not_lt.2 ((le_inv_comm₀ (norm_pos_iff.2 h0) hR).1 hz))
  have hsub := hA.subset_connectedComponentIn hpA hd
  intro z hz
  by_contra hn
  rw [mem_ball_zero_iff, not_lt] at hn
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans_le hn)
  apply hz.1
  refine Or.inr (hsub ⟨pt z⁻¹, mem_image_of_mem _ ?_, ?_⟩)
  · rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_anti₀ hR hn
  · exact (invert_pt_of_ne (inv_ne_zero hz0)).trans (by rw [inv_inv])

theorem flat_disk {L : Loop} {R : ℝ} (hL : L.trace ⊆ S43.disk R) : flat L.trace ⊆ ball 0 R := by
  intro z hz
  obtain ⟨w, hw, he⟩ := hL hz
  exact OnePoint.coe_injective he ▸ hw

end CriticalFK.P936
