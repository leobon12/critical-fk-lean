import CriticalFK.P204HalfChart
import CriticalFK.P204LocalRegularity
import IGBlueprint.Lib.N9_5FinField

/-! The slit mean is bounded and continuous on its domain, including
slits which pass through the coordinate pole. Its Gaussian law therefore
has the regularity needed for removal of the complementary trace. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint

namespace CriticalFK.P204
open S10

theorem slitMean_eq (a : ArcData) (z : ℂ) :
    slitMean a z = integerHeight a.level + heightGap -
      (halfCoord (slitChart a.arc) z).arg := by
  have h : 2 * heightGap / Real.pi = 1 := by
    unfold heightGap
    field_simp
  simp only [slitMean, h, one_mul]

theorem slitMean_bounded (a : ArcData) (z : ℂ) :
    |slitMean a z| ≤ |integerHeight a.level + heightGap| + Real.pi := by
  rw [slitMean_eq]
  exact (abs_sub _ _).trans (add_le_add le_rfl (Complex.abs_arg_le_pi _))

theorem slitMean_continuousOn {a : ArcData} (ha : a.arc.Simple) :
    ContinuousOn (slitMean a) (points (slitWindow a.arc)) := by
  have hf := (slitChart_spec_of_simple ha).1
  have hc := (halfCoord_diff hf).continuousOn
  have harg : ContinuousOn (fun z => (halfCoord (slitChart a.arc) z).arg)
      (pt ⁻¹' a.arc.traceᶜ) := by
    apply Complex.continuousOn_arg.comp hc
    intro z hz
    apply Complex.mem_slitPlane_iff.2
    exact Or.inr (ne_of_gt (halfCoord_spec hf hz).1)
  have he : slitMean a = fun z => integerHeight a.level + heightGap -
      (halfCoord (slitChart a.arc) z).arg := funext (slitMean_eq a)
  rw [he, slitWindow_points]
  exact continuousOn_const.sub harg

theorem slitMean_locallyIntegrable {a : ArcData} (ha : a.arc.Simple) :
    LocallyIntegrableOn (slitMean a) (points (slitWindow a.arc)) :=
  (slitMean_continuousOn ha).locallyIntegrableOn (slitWindow a.arc).isOpen.measurableSet

theorem slitWindow_admissible {a : Curve} (ha : a.Simple) :
    ZBAdmissible (slitWindow a) := by
  have hf := (Lib.N46_2Fin.disc_ext (slitChart_spec_of_simple ha).1).1
  apply P202.admissible_of_uniformization hf
  · rintro _ ⟨z, hz, rfl⟩
    rw [slitWindow_points] at hz
    exact hz
  · rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz

theorem slit_gff_regular {a : ArcData} (ha : a.arc.Simple) :
    ∀ᵐ h ∂gffLaw (slitWindow a.arc) (slitMean a), NegativeRegularity h :=
  ae_gff_bounded_regular (slitWindow_admissible ha) (slitMean_locallyIntegrable ha)
    (by positivity) (fun z _ => slitMean_bounded a z)

end CriticalFK.P204
