import CriticalFK.P1404Resample
import CriticalFK.P1404Slice
import CriticalFK.P564Tapes

/-! P1404: the private tapes of a chart; from fixed marks to the marked map and the marks together. That the raw key and the tapes are independent on the good charts: `P1404Shown`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1404
open I01 P562 P564

variable {c : FiniteChartCode}

/-- The private tapes of a chart. -/
def tapes (c : FiniteChartCode) (P : ℝ) (z : PalmSample × MosaicMarks) : Fin c.blocks → BlockSeeds :=
  fun b => actualBlockSeeds c b z.1 P z.2

theorem tapes_measurable (c : FiniteChartCode) (P : ℝ) : Measurable (tapes c P) :=
  measurable_pi_iff.2 fun b => seeds_measurable c b P

/-- From fixed marks to the marked map and the marks together, on any set of marks; for any reading T of the tapes. -/
theorem rect_of {P : ℝ} (hP : 0 < P) {T : PalmSample × MosaicMarks → Fin c.blocks → BlockSeeds} (hT : Measurable T) {B : Set MosaicMarks} (hB : MeasurableSet B)
    (K : Set (RawChartKey c)) {S : Set (Fin c.blocks → BlockSeeds)} (hS : MeasurableSet S)
    (h : ∀ m, pairLaw P {x | (Good c P x m ∧ rawChartKey c x P m ∈ K) ∧ T (x,m) ∈ S} =
      pairLaw P {x | Good c P x m ∧ rawChartKey c x P m ∈ K} * (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) S) :
    ((pairLaw P).prod mosaicMarkLaw) {z | (z.2 ∈ B ∧ Good c P z.1 z.2 ∧ rawChartKey c z.1 P z.2 ∈ K) ∧ T z ∈ S} =
      ((pairLaw P).prod mosaicMarkLaw) {z | z.2 ∈ B ∧ Good c P z.1 z.2 ∧ rawChartKey c z.1 P z.2 ∈ K} *
        (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) S := by
  have : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P505.ring_law hP
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have : MeasurableSingletonClass (BlockAtoms c) := Pi.instMeasurableSingletonClass
  have : MeasurableSingletonClass (RawChartKey c) := Prod.instMeasurableSingletonClass
  have hA : MeasurableSet {z : PalmSample × MosaicMarks | z.2 ∈ B ∧ Good c P z.1 z.2 ∧ rawChartKey c z.1 P z.2 ∈ K} :=
    (measurable_snd hB).inter ((measurableSet_setOfPred.2 (good_measurable c P)).inter
      ((rawChartKey_measurable c P) (Set.to_countable K).measurableSet))
  have hA' : MeasurableSet {z : PalmSample × MosaicMarks |
      (z.2 ∈ B ∧ Good c P z.1 z.2 ∧ rawChartKey c z.1 P z.2 ∈ K) ∧ T z ∈ S} := hA.inter (hT hS)
  rw [Measure.prod_apply_symm hA', Measure.prod_apply_symm hA, ← lintegral_mul_const _ (measurable_measure_prodMk_right hA)]
  refine lintegral_congr fun m => ?_
  by_cases hm : m ∈ B
  · simpa [hm] using h m
  · simp [hm]

end CriticalFK.P1404
