import CriticalFK.P59BoundaryScalar
import CriticalFK.P59RealCompleteness
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P59.Boundary
open S32
lemma derivative_scalar_exists (hA : S32.C0_Masses) (hC : S32.C4_L2Cauchy)
    (hD1 : S32.D1_Ceilings) (hD2 : S32.D2_BadMass) (hE0 : S32.E0_JointAdditiveZero)
    {z : ℝ} {r : ℝ} (hr : 0 < r) {K : Set ℝ} (hK : IsCompact K)
    (hKD : K ⊆ edgeInterval z r) (f : C(ℝ, ℝ)) (hf : NonnegTest K f) :
    ∃ L : Fld (S01.diskWindow z r) → ℝ, Measurable L ∧
      TendstoInMeasure (S01.diskLaw z r) (fun T => derivMass T f) atTop L := by
  letI := diskLaw_probability z r
  have hc := derivative_cauchy hA hC hD1 hD2 hE0 hr hK hKD f hf
  exact exists_limit_of_cauchy_real
    (X := fun T => derivMass (U := S01.diskWindow z r) T f)
    (fun T => measurable_derivMass (U := S01.diskWindow z r) T f) hc

end CriticalFK.P59.Boundary
