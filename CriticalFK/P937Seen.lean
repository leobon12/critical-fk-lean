import CriticalFK.P616Defs
import CriticalFK.P723Scale
import CriticalFK.P626Area
import CriticalFK.P157Inside
import CriticalFK.P209Sides

/-! P937, part 2 (deterministic): a cut of the disk at the image of a loop in the common window is the inner half of a cut of the sphere. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P937
open S49 P616 P723
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

theorem turn_eq {c : ℂ} (hc : c ≠ 0) : turn c = mulS c hc := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact (mulS_pt (hc := hc) z).symm

theorem disk_sub {L : Loop} {R : ℝ} (h : L.trace ⊆ S43.disk R) : pole ∉ L.trace := pole_of_sub h

/-- The inside of a loop in a round disk lies in this disk. -/
theorem inner_disk {L : Loop} {R : ℝ} (hR : 0 < R) (h : L.trace ⊆ S43.disk R) : loopInterior L ⊆ S43.disk R := by
  have hd := IGBlueprint.Lib.N25_6Land.compl_ball (x := 0) hR
  intro z hz
  by_contra hn
  refine hz (Or.inr ?_)
  exact hd.2.1.isPreconnected.subset_connectedComponentIn (by rintro ⟨x, -, h⟩; exact OnePoint.coe_ne_infty x h)
    (compl_subset_compl.2 h) hn

theorem points_core (K : ℝ) : points (coreWin K) = {z | z ≠ 0 ∧ ‖z‖ < Real.exp K} :=
  ((isOpen_ne).inter (isOpen_lt continuous_norm continuous_const)).interior_eq

theorem inside_core {L : Loop} {K : ℝ} (h : L.trace ⊆ S43.disk (Real.exp K)) : inside L ⊆ points (coreWin K) := by
  rw [points_core]
  rintro z ⟨h1, h2⟩
  obtain ⟨w, hw, e⟩ := inner_disk (Real.exp_pos K) h h1
  refine ⟨h2, ?_⟩
  rw [← show w = z from OnePoint.coe_injective e]
  exact mem_ball_zero_iff.1 hw

theorem core_le (K : ℝ) : coreWin K ≤ deletedPlane := by
  intro z hz
  change z ∈ points (coreWin K) at hz
  rw [points_core] at hz
  change z ∈ points deletedPlane
  rw [P626.points_deleted]
  exact hz.1

/-- **The inside is the same after `z ↦ c z`.** -/
theorem inner_of_seen {K : ℝ} {c : ℂ} {x : Core} {y : Ball} (S : Seen K c x y) (hg : P47.CriticalGood y.1) {L M : Loop} (hs : L.IsSimple)
    (h0 : S08.surroundsZero L) (hL : L.trace ⊆ S43.disk (Real.exp K)) (hM : M.trace = turn c '' L.trace) {q : ℂ} {O : Rim} {I : Core}
    (H : LoopHole pWin (pt 1) x.1 x.2 M q O I) (hI : Charted I.1) : Inner deletedPlane y.1 y.2 L (c⁻¹ * q) I := by
  have hc := S.scale.1
  have hp := disk_sub hL
  have hML : M = L.map (mulS c hc) := by
    apply P209.loop_eq_of_trace_eq H.simple (mul_simple hs)
    rw [hM, turn_eq hc, mul_trace]
  subst hML
  obtain ⟨b, hb, hIf, hIl, -⟩ := H.inner
  have hin := mul_inside (hc := hc) hs hp
  have hback : ∀ A : Set ℂ, (fun z => c⁻¹ * z) '' ((fun z => c * z) '' A) = A := fun A => by
    rw [image_image]
    simp only [inv_mul_cancel_left₀ hc, image_id']
  have hb' := ringChart_mul hb (inv_ne_zero hc)
  rw [hin, hback, mul_trace, flat_mul, hback] at hb'
  have hcore : Conf (fun z => c⁻¹ * b z) pWin (coreWin K) := P626.ringChart_conf hb' (inside_core hL)
  have hcx : Conf (fun z => c * z) (coreWin K) pWin := by
    apply conf_mul hc
    rw [points_core, P615.points_ringWin]
    rintro z ⟨h1, h2⟩
    refine ⟨norm_pos_iff.2 (mul_ne_zero hc h1), ?_⟩
    rw [norm_mul]
    exact (mul_lt_mul_of_pos_left h2 (norm_pos_iff.2 hc)).trans S.scale.2
  have hf : I.1 = chg 2 pWin (fun z => c⁻¹ * b z) y.1 := by
    rw [← MoT.S03S2.chg_rest 2 hcore (core_le K), S.field, chg_comp 2 hcx hcore, hIf]
    refine MoT.S03S2.chg_congr' 2 (fun z _ => ?_) _
    exact (mul_inv_cancel_left₀ hc (b z)).symm
  have hsub : inside L ⊆ points deletedPlane := fun z hz => core_le K (inside_core hL hz)
  refine ⟨hs, h0, ?_, ⟨_, hb', hf, ?_, ?_⟩, H.finite, hI⟩
  · intro z hz
    obtain ⟨w, -, rfl⟩ := hL hz
    refine ⟨w, ?_, rfl⟩
    rw [P626.points_deleted]
    rintro (rfl : w = 0)
    exact P626.zero_not_trace h0 hz
  · -- the loops
    obtain ⟨β, hβ⟩ := S.loops
    obtain ⟨e, he⟩ := hIl
    have hLd : pt '' inside L ⊆ S43.disk (Real.exp K) := by
      rintro _ ⟨z, hz, rfl⟩
      exact inner_disk (Real.exp_pos K) hL hz.1
    have himg : pt '' inside (L.map (mulS c hc)) = mulS c hc '' (pt '' inside L) := by
      rw [hin, image_image, image_image]
      exact image_congr fun z _ => (mulS_pt z).symm
    have hMd : pt '' inside (L.map (mulS c hc)) ⊆ S43.disk (‖c‖ * Real.exp K) := by
      rw [himg]
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hLd hu
      refine ⟨c * z, mem_ball_zero_iff.2 ?_, (mulS_pt (hc := hc) z).symm⟩
      rw [norm_mul]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) (norm_pos_iff.2 hc)
    let g : {i : Occurrence y.2 // (occurrenceLoop i).trace ⊆ pt '' inside L} ≃
        {i : Occurrence x.2 // (occurrenceLoop i).trace ⊆ pt '' inside (L.map (mulS c hc))} :=
      (Equiv.subtypeSubtypeEquivSubtype fun {i} (h : (occurrenceLoop i).trace ⊆ pt '' inside L) => h.trans hLd).symm.trans
        ((β.subtypeEquiv fun i => by
          rw [hβ i, turn_eq hc, himg]
          exact (image_subset_image_iff (mulS c hc).injective).symm).trans
          (Equiv.subtypeSubtypeEquivSubtype fun {i} (h : (occurrenceLoop i).trace ⊆ pt '' inside (L.map (mulS c hc))) => h.trans hMd))
    have hgt : ∀ i, (occurrenceLoop (g i).1).trace = mulS c hc '' (occurrenceLoop i.1).trace := fun i => by
      have := hβ ⟨i.1, i.2.trans hLd⟩
      rw [turn_eq hc] at this
      exact this
    refine ⟨e.trans g.symm, fun i => ⟨(he i).1, (he i).2.1, ?_⟩⟩
    have h1 := hgt (g.symm (e i))
    rw [g.apply_symm_apply, (he i).2.2] at h1
    apply (mulS c hc).injective.image_injective
    change mulS c hc '' (occurrenceLoop (g.symm (e i)).1).trace = _
    rw [← h1, image_image]
    refine image_congr fun u hu => ?_
    obtain ⟨z, -, rfl⟩ := (he i).2.1 hu
    change pt (b z) = mulS c hc (pt (c⁻¹ * b z))
    rw [mulS_pt, mul_inv_cancel_left₀ hc]
  · rw [hf]
    exact P626.inner_area_map hb' hsub hg

#print axioms inner_of_seen
end CriticalFK.P937
