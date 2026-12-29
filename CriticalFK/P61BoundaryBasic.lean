import CriticalFK.S32StatementsLimits
import CriticalFK.S32TruthTests
import CriticalFK.P61Basic
import CriticalFK.P62Basic
import MoT.S03A9AE
import IGBlueprint.Lib.N25_2GffLaw

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32

theorem diskLaw_probability (z : ℝ) (r : ℝ) :
    IsProbabilityMeasure (S01.diskLaw z r) :=
  Lib.N25_2.isProbabilityMeasure_gffLaw
    (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) locallyIntegrableOn_zero

theorem diskChaos_measurable (z : ℝ) (r : ℝ) : Measurable (diskChaos z r) := by
  unfold diskChaos
  split_ifs with h
  · exact h.choose_spec.1
  · exact measurable_const

theorem diskChaos_local (z : ℝ) (r : ℝ) :
    ∀ᵐ h ∂S01.diskLaw z r, S04.LocalFiniteOn (edgeInterval z r) (diskChaos z r h) := by
  unfold diskChaos
  split_ifs with h
  · exact h.choose_spec.2.1
  · exact ae_of_all _ fun _ => ⟨by simp, by simp⟩

theorem diskChaos_eval_measurable (z : ℝ) (r : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) : Measurable (fun h => diskChaos z r h A) :=
  (Measure.measurable_coe hA).comp (diskChaos_measurable z r)

theorem mass_pos_of_integral_pos {μ : Measure ℝ} {f : ℝ → ℝ} {A : Set ℝ}
    (hf : Function.support f ⊆ A) (h : 0 < ∫ x, f x ∂μ) : 0 < μ A := by
  by_contra hn
  have hz : μ A = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hn)
  have he : f =ᵐ[μ] 0 := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∉ A from measure_eq_zero_iff_ae_notMem.mp hz] with x hx
    exact Function.notMem_support.mp (fun hs => hx (hf hs))
  exact (ne_of_gt h) (integral_eq_zero_of_ae he)

end CriticalFK.P61.Boundary
