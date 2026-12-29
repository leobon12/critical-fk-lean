import CriticalFK.F01FiniteCover

/-! Any compact subset avoiding one point of a complex sphere is contained in
a single analytic chart. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt pole value)

namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

theorem compact_chart_neighborhood (T : X ≃ₜ Sph) {K : Set X}
    (hK : IsCompact K) (hp : T.symm pole ∉ K) : A.HasChartNeighborhood K := by
  have hfin : ∀ x ∈ K, T x ≠ pole := by
    intro x hx he
    exact hp ((T.symm_apply_eq.mpr he.symm).symm ▸ hx)
  have hc : ContinuousOn (fun x => value (T x)) K := by
    intro x hx
    exact ((MoT.S16C7.value_cont (hfin x hx)).comp T.continuous.continuousAt).continuousWithinAt
  have hb := (hK.image_of_continuousOn hc).isBounded
  obtain ⟨R, hR, hbound⟩ := hb.exists_pos_norm_le
  have hsub : K ⊆ diskParameter T '' closedRect (-R) R (-R) R := by
    intro x hx
    have hn := hbound (value (T x)) (mem_image_of_mem (fun y => value (T y)) hx)
    have hr := abs_le.mp ((Complex.abs_re_le_norm (value (T x))).trans hn)
    have hi := abs_le.mp ((Complex.abs_im_le_norm (value (T x))).trans hn)
    refine ⟨value (T x), ⟨hr.1, hr.2, hi.1, hi.2⟩, ?_⟩
    change T.symm (pt (value (T x))) = x
    rw [MoT.S16C7.pt_value (hfin x hx), T.symm_apply_apply]
  exact (A.rectangle_chart_neighborhood T (by linarith) (by linarith)).mono A hsub

end CriticalFK.F01.ComplexAtlas
