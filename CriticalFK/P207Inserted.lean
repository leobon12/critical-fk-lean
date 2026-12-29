import CriticalFK.S10DefsChangeDomain
import CriticalFK.P207Bayes
import IGBlueprint.Lib.N2_3Restrict
import LQGMetric.Field.StandardBorelRange

/-! The selected inserted-field kernels and their exact density under
a fixed joint tilt. Construction and identification of that joint tilt
remain the analytic obligations of U6.1g. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set IGBlueprint
open scoped ENNReal

namespace CriticalFK.P207
open S10

theorem insertedKernel_disintegrates {V : Window}
    (P : Measure (Curve × Fld V)) [IsFiniteMeasure P] :
    Disintegrates P Prod.fst Prod.snd (insertedKernel P) := by
  letI : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  apply Classical.epsilon_spec
  refine ⟨P.condKernel, ?_⟩
  simpa only [Disintegrates, Prod.mk.eta, Measure.map_id', Measure.fst] using
    (P.disintegrate P.condKernel).symm

theorem inserted_rnDeriv_of_joint_tilt {V : Window}
    (P T : Measure (Curve × Fld V)) [IsFiniteMeasure P] [IsFiniteMeasure T]
    (w : Fld V → ℝ≥0∞) (hw : Measurable w)
    (hpos : ∀ᵐ z ∂P, 0 < w z.2)
    (hTilt : T = P.withDensity (fun z => w z.2)) :
    ∀ᵐ a ∂P.map Prod.fst, ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      (insertedKernel T a).rnDeriv (insertedKernel P a) =ᵐ[insertedKernel P a]
        fun f => c * w f := by
  letI : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  apply selected_conditional_rnDeriv_of_joint_tilt P T
    (insertedKernel P) (insertedKernel T)
  · simpa only [Disintegrates, Prod.mk.eta, Measure.map_id', Measure.fst] using
      insertedKernel_disintegrates P
  · simpa only [Disintegrates, Prod.mk.eta, Measure.map_id', Measure.fst] using
      insertedKernel_disintegrates T
  · exact hw
  · exact hpos
  · exact hTilt

end CriticalFK.P207
