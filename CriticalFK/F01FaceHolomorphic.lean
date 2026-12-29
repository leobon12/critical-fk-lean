import CriticalFK.F01FlatSeams
import CriticalFK.F01FlatInterior
import CriticalFK.F01LineRemovability

/-! Holomorphicity on face interiors extends through all flat seams by continuity. -/

noncomputable section
open Set Filter Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem holomorphic_flat_of_facewise (S : P.Space ≃ₜ Sph) {U : Set P.Space}
    (hU : IsOpen U) {f : P.Space → ℂ} (hc : ContinuousOn f U)
    (hf : ∀ (i : Fin n) (p : Triangle), IsInterior p → P.face i p ∈ U →
      DifferentiableAt ℂ (fun w => f ((P.interiorChart i).symm w)) (triangleCoord p))
    (e : OpenPartialHomeomorph P.Space ℂ) (he : P.IsFlatChart e)
    (z : ℂ) (hz : z ∈ e.target) (hzu : e.symm z ∈ U) :
    DifferentiableAt ℂ (fun w => f (e.symm w)) z := by
  classical
  obtain ⟨L, hLfin, hLne, hLlocal⟩ := P.flatChart_local_seams S e he (e.map_target hz)
  let : Fintype L := hLfin.fintype
  let O : Set ℂ := e.target ∩ e.symm ⁻¹' U
  have hO : IsOpen O := e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  have hzO : z ∈ O := ⟨hz, hzu⟩
  have hlocal := (e.continuousAt_symm hz).eventually hLlocal
  obtain ⟨V, hVsub, hVopen, hzV⟩ := mem_nhds_iff.mp
    (inter_mem (hO.mem_nhds hzO) hlocal)
  have hVO : V ⊆ O := fun w hw => (hVsub hw).1
  have hgc : ContinuousOn (fun w => f (e.symm w)) V :=
    hc.comp (e.continuousOn_symm.mono (fun w hw => (hVO hw).1))
      (fun w hw => (hVO hw).2)
  have hdV : DifferentiableOn ℂ (fun w => f (e.symm w)) V := by
    apply holomorphic_across_finite_lines (Finset.univ : Finset L)
      (fun l => l.val.1) (fun l => l.val.2) (fun l => hLne l.val l.property) hVopen hgc
    intro w hw hoff
    obtain ⟨i, p, hp⟩ := P.faces_cover (e.symm w)
    have hpi : IsInterior p := by
      by_contra hpi
      obtain ⟨l, hl, hzero⟩ := (hVsub hw).2 i p hp hpi
      have hnonzero := hoff ⟨l, hl⟩ (Finset.mem_univ _)
      rw [e.right_inv (hVO hw).1] at hzero
      exact hnonzero hzero
    have hpu : P.face i p ∈ U := by rw [hp]; exact (hVO hw).2
    have hps : P.face i p ∈ e.source := by rw [hp]; exact e.map_target (hVO hw).1
    have hd := P.flatChart_differentiable_of_interior e he i hpi hps f (hf i p hpi hpu)
    simpa only [hp, e.right_inv (hVO hw).1] using hd
  exact hdV.differentiableAt (hVopen.mem_nhds hzV)

end CriticalFK.F01.SidePairing
