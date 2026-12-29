import CriticalFK.P59Scalar
import CriticalFK.P59RealCompleteness
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P59
open S31
lemma derivative_scalar_exists (hA : S31.A3_Masses) (hC : S31.C4_L2Cauchy)
    (hD1 : S31.D1_Ceilings) (hD2 : S31.D2_BadMass) (hE0 : S31.E0_JointAdditiveZero)
    {z : ℂ} {r : ℝ} (hr : 0 < r) {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ Metric.ball z r) (f : C(ℂ, ℝ)) (hf : NonnegTest K f) :
    ∃ L : Fld (S01.diskWindow z r) → ℝ, Measurable L ∧
      TendstoInMeasure (S01.diskLaw z r) (fun T => derivMass T f) atTop L := by
  letI := diskLaw_probability z r
  have hc := derivative_cauchy hA hC hD1 hD2 hE0 hr hK hKD f hf
  exact exists_limit_of_cauchy_real
    (X := fun T => derivMass (U := S01.diskWindow z r) T f)
    (fun T => measurable_derivMass (U := S01.diskWindow z r) T f) hc

end CriticalFK.P59
