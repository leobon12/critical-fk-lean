import CriticalFK.P620Core
import CriticalFK.P619Joint
import CriticalFK.P602Base

/-! P775: the test of `cutMoment` as a Borel function of field, log-radius and shape. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P775
open S49 S08 P619

/-- The integrand of the moment, for a perimeter `e`. -/
def weigh (p : ℝ) (h : CField) (e : ℝ≥0∞) : ℝ≥0∞ :=
  {h : CField | (mass 2 h).toReal ∈ Icc 1 (Real.exp 1)}.indicator
    (fun h => ENNReal.ofReal ((e.toReal / Real.sqrt (mass 2 h).toReal) ^ p)) h

theorem measurable_mass : Measurable (mass 2 : CField → ℝ≥0∞) := by
  unfold S49.mass S41.area
  simp only [ite_true]
  exact (Measure.measurable_coe MeasurableSet.univ).comp (P47.measurable_criticalChaos deletedPlane)

theorem measurableSet_area : MeasurableSet {h : CField | (mass 2 h).toReal ∈ Icc 1 (Real.exp 1)} :=
  measurable_mass.ennreal_toReal measurableSet_Icc

theorem measurable_weigh (p : ℝ) : Measurable fun x : CField × ℝ≥0∞ => weigh p x.1 x.2 := by
  have hm : Measurable fun x : CField × ℝ≥0∞ => (mass 2 x.1).toReal :=
    (measurable_mass.comp measurable_fst).ennreal_toReal
  exact Measurable.ite (hm measurableSet_Icc)
    ((measurable_snd.ennreal_toReal.div hm.sqrt).pow_const p).ennreal_ofReal measurable_const

theorem cutMoment_eq (p : ℝ) (J : Measure (Rec deletedPlane)) :
    P620.cutMoment J p = ∫⁻ r, weigh p r.1.1.1 (perim 2 r.core.1) ∂J := by
  have hs : MeasurableSet {r : Rec deletedPlane | (mass 2 r.1.1.1).toReal ∈ Icc 1 (Real.exp 1)} :=
    measurableSet_area.preimage measurable_fst.fst.fst
  unfold P620.cutMoment
  rw [← lintegral_indicator hs]
  rfl

theorem heightMoment_eq (p : ℝ) : P620.heightMoment p =
    ∫⁻ z, ∫⁻ b, weigh p (twoEndedAt z) (ell b.1 b.2 (twoEndedAt z)) ∂chainCampbell whole ∂heightLaw := by
  have hs : MeasurableSet {z | (mass 2 (twoEndedAt z)).toReal ∈ Icc 1 (Real.exp 1)} :=
    measurableSet_area.preimage P602.measurable_twoEndedAt
  unfold P620.heightMoment
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun z => ?_
  by_cases hz : (mass 2 (twoEndedAt z)).toReal ∈ Icc 1 (Real.exp 1)
  · simp only [weigh, indicator, mem_ofPred_eq, hz, ite_true]
    rfl
  · simp only [weigh, indicator, mem_ofPred_eq, hz, ite_false, lintegral_zero]

end CriticalFK.P775
