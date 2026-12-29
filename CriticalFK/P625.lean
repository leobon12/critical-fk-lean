import CriticalFK.P625Collar
import CriticalFK.P625Law
import CriticalFK.S49Statements1

/-! P625: simultaneous conformal-collar covariance of the critical disk boundary length. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P625
open S49

/-- Boundary length is covariant in every conformal collar, on one common full event. -/
theorem E1_charted_of : CriticalFK.S49.E1_charted := by
  intro l hl
  haveI := standard_diskState
  haveI : StandardBorelSpace PField := LQGMetric.standardBorelSpace_distOn _
  haveI := marked_sfinite l
  have hg : ∀ᵐ d ∂markedDisk 2 l, Charted (discOf 2 d) := by
    filter_upwards [marked_good hl, P607.markedDisk_inside hl] with d hd hz
    rw [discOf_halfDisk d hz]
    exact charted_diskP (P468.critical_boundary_full_moved hd (P607.fromPoint d.2 hz))
  have hm := P607.aemeasurable_discOf hl
  unfold discLaw
  rw [Measure.map_congr hm.ae_eq_mk]
  apply MoT.S34J1.ae_map' hm.measurable_mk
  filter_upwards [hg, hm.ae_eq_mk] with d hd he
  rwa [← he]

#print axioms E1_charted_of
end CriticalFK.P625
