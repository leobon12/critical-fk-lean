import CriticalFK.P73ForwardCut
import CriticalFK.P73RingRetraction

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03 P84 P84.RingData

variable {n : ℕ+} {p : ℕ} {T : Decorated n} (h : IsDisk p T)
  {c : Dart n → Bool} (hc : IsColoring T c) (a : BlueCrossed T c)

theorem forwardCut_onlyFlip (x : (forwardCut h hc a).ring.Y) :
    (forwardCut h hc a).F (ringOnlyFlip (forwardCut h hc a).ring x) =
      partialFlip (loopEdgeSet T (forwardLoop a)) ((forwardCut h hc a).F x) := by
  rcases x with z | ⟨i, b⟩
  · rw [ringOnlyFlip_old]
    exact (if_neg (Finset.mem_compl.mp z.property)).symm
  · rw [ringOnlyFlip_link, (forwardCut h hc a).F_flip]
    exact (if_pos ((mem_loopEdgeSet T _ _).mpr (forwardLink_loop h hc a i b))).symm

theorem forwardCut_cutFace : Function.Semiconj (forwardCut h hc a).F
    (ringCutFace (forwardCut h hc a).ring) (loopCutPerm T (forwardLoop a)) := by
  intro x
  change (forwardCut h hc a).F ((forwardCut h hc a).ring.gNext (ringOnlyFlip _ x)) = _
  rw [(forwardCut h hc a).F_next, forwardCut_onlyFlip]
  rfl

theorem forwardCut_boundary : (forwardCut h hc a).ring.p =
    submapBoundary T.1.val (loopEdgeSet T (forwardLoop a))ᶜ := by
  let C := forwardCut h hc a
  let G := C.ring
  let q : Dart n → ForwardOutside a := fun x => ringRetract G (C.F.symm x)
  have hq : ∀ x : ForwardOutside a, q x.val = x := by
    intro x
    have hh : C.F.symm x.val = .inl x := C.F.symm_apply_eq.mpr rfl
    change ringRetract G (C.F.symm x.val) = x
    rw [hh]; rfl
  have hm : ∀ x, q (loopCutPerm T (forwardLoop a) (C.F x)) = ringRetract G (ringCutFace G x) := by
    intro x
    change ringRetract G (C.F.symm _) = _
    rw [← forwardCut_cutFace h hc a x, C.F.symm_apply_apply]
  have hr := returnPerm_retraction (loopCutPerm T (forwardLoop a)) (ForwardOutside a) G.p q hq
    (fun x => by
      change q (loopCutPerm T (forwardLoop a) (C.F (.inl x))) = _
      rw [hm, ringRetract_first]) (by
      intro x hx
      obtain ⟨y | ⟨i,b⟩, rfl⟩ := C.F.surjective x
      · exact (hx y.property).elim
      · rw [hm, ringRetract_skip]
        change _ = ringRetract G (C.F.symm (C.F (.inr (i,b))))
        rw [C.F.symm_apply_apply])
  rw [loopCutPerm_eq] at hr
  rw [returnPerm_inv, ← submap_boundary_return, inv_inv] at hr
  exact hr.symm

#print axioms forwardCut_boundary
end CriticalFK.P73
