import CriticalFK.S03DefsUnits
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! A family of probability measures whose bounded continuous integrals are measurable in
the parameter is a kernel. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P564

variable {S N : Type*} [MeasurableSpace S] [TopologicalSpace N] [MeasurableSpace N]
  [BorelSpace N] [HasOuterApproxClosed N]

theorem measurable_of_integrals (q : S → Measure N) (hq : ∀ s, IsProbabilityMeasure (q s))
    (h : ∀ ψ : BoundedContinuousFunction N ℝ, Measurable fun s => ∫ x, ψ x ∂q s) :
    Measurable q := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    ((BorelSpace.measurable_eq (α := N)).trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed fun F (hF : IsClosed F) => ?_
  refine measurable_of_tendsto_metrizable (f := fun n s => ∫⁻ x, hF.apprSeq n x ∂q s)
    (fun n => ?_) (tendsto_pi_nhds.2 fun s => HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (q s))
  let ψ : BoundedContinuousFunction N ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (hF.apprSeq n x : ℝ)) (by fun_prop) 1 fun x => by
      have := HasOuterApproxClosed.apprSeq_apply_le_one hF n x
      simpa using (by exact_mod_cast this : (hF.apprSeq n x : ℝ) ≤ 1)
  have he : (fun s => ∫⁻ x, hF.apprSeq n x ∂q s) = fun s => ENNReal.ofReal (∫ x, ψ x ∂q s) := by
    funext s
    have h1 := BoundedContinuousFunction.toReal_lintegral_coe_eq_integral (hF.apprSeq n) (q s)
    change _ = ENNReal.ofReal (∫ x, (hF.apprSeq n x : ℝ) ∂q s)
    rw [← h1, ENNReal.ofReal_toReal]
    exact (BoundedContinuousFunction.lintegral_lt_top_of_nnreal _ _).ne
  rw [he]
  exact (h ψ).ennreal_ofReal

#print axioms measurable_of_integrals
end CriticalFK.P564
