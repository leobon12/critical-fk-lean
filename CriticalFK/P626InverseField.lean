import CriticalFK.P626InverseGeometry
import CriticalFK.P625Collar

/-! Inversion exchanges the actual pulled fields, before taking any limits. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P626
open S49 ST3 Lib.SphereTopology

theorem conf_inverse : Conf (fun z : ℂ => z⁻¹) deletedPlane deletedPlane := by
  simpa only [one_div] using MoT.S04C1.conf_inv_plane

theorem inverse_chart_field {W : Window} {a : ℂ → ℂ}
    (ha : Conf a W deletedPlane) (h : Fld deletedPlane) :
    chg 2 W (fun z => (a z)⁻¹) (inverseField h) = chg 2 W a h := by
  have hc : Conf (fun z => (a z)⁻¹) W deletedPlane := conf_inverse.comp ha
  change chg 2 W (fun z => (a z)⁻¹)
    (chg 2 deletedPlane (fun z => 1 / z) h) = _
  rw [chg_comp 2 MoT.S04C1.conf_inv_plane hc]
  simp only [Function.comp_def, one_div, inv_inv]

theorem inner_subset_deleted (L : Loop) : inside L ⊆ points deletedPlane := by
  rw [points_deleted]
  exact sdiff_subset_compl _ _

theorem inverse_inner_field {L : Loop} {p : ℂ} {r : ℝ} {b : ℂ → ℂ}
    (hb : RingChart r (inside L) (flat L.trace) p b) (h : Fld deletedPlane) :
    chg 2 (ringWin r) (fun z => (b z)⁻¹) (inverseField h) =
      chg 2 (ringWin r) b h :=
  inverse_chart_field (ringChart_conf hb (inner_subset_deleted L)) h

theorem inverse_outer_field {L : Loop} {p : ℂ} {r : ℝ} {a : ℂ → ℂ}
    (ha : RingChart r (outside deletedPlane L) (flat L.trace) p a)
    (h : Fld deletedPlane) :
    chg 2 (ringWin r) (fun z => (a z)⁻¹) (inverseField h) =
      chg 2 (ringWin r) a h :=
  inverse_chart_field (ringChart_conf ha inter_subset_left) h

theorem inverse_chart_measure {r : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart r U K p a) (hU : U ⊆ points deletedPlane)
    (h : Fld deletedPlane) :
    (circleLen 2 (chg 2 (ringWin r) (fun z => (a z)⁻¹) (inverseField h))).map
        (fun z => (a z)⁻¹) =
      ((circleLen 2 (chg 2 (ringWin r) a h)).map a).map (fun z : ℂ => z⁻¹) := by
  rw [inverse_chart_field (ringChart_conf ha hU)]
  have hm := P625.aem_supported P88.meas_circle (P625.length_supported (chg 2 (ringWin r) a h))
    (ha.cont.mono subset_union_right)
  exact (AEMeasurable.map_map_of_aemeasurable measurable_inv.aemeasurable hm).symm

end CriticalFK.P626

#print axioms CriticalFK.P626.inverse_chart_field
#print axioms CriticalFK.P626.inverse_chart_measure
