import CriticalFK.P902Geometry
import CriticalFK.P902Root

/-! The closed charts required by the P622 validity assembly. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P902
open S49 P622

theorem innerCharts_of : InnerCharts := by
  intro v b hb hc hi z l hz hl
  exact closed_side v false hz hl v.M.symm
    (P46.isMobius_symm _ (dilation_mobius v)) b b
    (cring_zero ▸ hc) (cring_zero ▸ hi) (full_hol hb hc)
    (inner_image v hb hc hi) (fun _ _ => rfl)

theorem outerCharts_of : OuterCharts := by
  intro v c g hc hgc hgi hg he z l hz hl
  let N := Lib.SphereTopology.invertHomeo.trans v.M.symm
  apply closed_side v true hz hl N
    (P46.isMobius_trans _ _ (P46.isMobius_symm _ (dilation_mobius v)) invert_mobius)
    g c (cring_zero ▸ hgc) (cring_zero ▸ hgi) (full_hol hg hgc)
    (outer_image v hgc hgi hg)
  intro w hw
  have hn : c w ≠ 0 := by
    have hm : c w ∈ outside deletedPlane v.r.1.2 := hc.image ▸ mem_image_of_mem c hw
    have hm' := interior_subset hm.1
    exact hm'
  change v.M.symm (invert (pt (g w))) = v.M.symm (pt (c w))
  rw [← he (Or.inl hw), Lib.SphereTopology.invert_pt_of_ne (inv_ne_zero hn), inv_inv]

/-- The P622 closed-chart obligation, with no additional assumptions. -/
theorem Gap1_of : CriticalFK.P622.Gap1 :=
  Gap1_outline innerCharts_of outerCharts_of

#print axioms Gap1_of
end CriticalFK.P902
