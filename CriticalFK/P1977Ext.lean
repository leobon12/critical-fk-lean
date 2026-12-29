import CriticalFK.P211Shift
import CriticalFK.P202Lift
import CriticalFK.P50Pins
import CriticalFK.P201Splice
import SupercriticalConformalCovariance.Markov.GeneralVersion
import SupercriticalConformalCovariance.Markov.GeneratedVersion
import InteractingSLE.GFF.Markov
import GaussianLQG.Uniform.Limit.Basic

/-! P1977, part 2: **almost every free field of a domain is the restriction of a field of the plane** (the free field with boundary value 0, continued by 0:
`SupercriticalConformalCovariance.Markov`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric (ZBAdmissible)
open scoped ENNReal Classical
namespace CriticalFK.P1977

theorem extends_of {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → LQGMetric.DistC} (hh : LQGMetric.IsWholePlaneGFF h P)
    {D : Window} (hD : ZBAdmissible D) (m : ℝ) :
    ∃ H : Ω → PlaneField, Measurable H ∧ P.map (fun ω => restrictField D (H ω)) = gffLaw D fun _ => m := by
  obtain ⟨F, hF, h1, -⟩ := SupercriticalConformalCovariance.Markov.exists_measurable_zeroExtension_map hh hD
  have h2 := SupercriticalConformalCovariance.Markov.isZeroBoundaryGFF_restrict_of_version hh hD (hF.comp hh.measurable) h1
  have e : ∀ T : LQGMetric.DistC, LQGMetric.restrictTo D T = restrictField D (T : PlaneField) := fun T => by
    refine MoT.S03S2.fext fun φ => ?_
    rw [MoT.S03F1.restrict_eval le_top, InteractingSLE.GFF.restrictTo_apply]
    refine congrArg T (DFunLike.coe_injective ?_)
    exact (LQGMetric.MarkovGerm.coe_extC φ).trans (P201.coe_up le_top φ).symm
  have h3 : GFF P (fun ω => restrictField D (F (h ω) : PlaneField)) fun _ => 0 := by
    refine ⟨inferInstance, ?_, ?_⟩
    · simp only [← e]; exact h2.measurable
    · simp only [← e, zero_mul, integral_zero, sub_zero]; exact h2.process
  have h4 := Lib.N27_1Fin.map_eq_gff hD (P202.locInt_const _ _) h3
  have m1 : Measurable fun ω => (F (h ω) : PlaneField) := hF.comp hh.measurable
  refine ⟨fun ω => shift (F (h ω) : PlaneField) m, (P211.meas_shift m).comp m1, ?_⟩
  have m2 : Measurable fun ω => restrictField D (F (h ω) : PlaneField) := (Lib.N2_3R.measurable_restrictField le_top).comp m1
  have h5 := P211.gff_up hD 0 m
  rw [← h4, Measure.map_map (P211.meas_shift m) m2, zero_add] at h5
  rw [← h5]
  exact congrArg (fun f => Measure.map f P) (funext fun ω => P50.restrict_shift le_top _ _)

end CriticalFK.P1977
