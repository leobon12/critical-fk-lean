import CriticalFK.P574Tape
import CriticalFK.P395Lift
import CriticalFK.I01StatementsActual10

/-! The enlarged experiment projects to the main experiment, without hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P574
open I01 S08

lemma helper_marginal (d p : ℕ) :
    (helperLaw d p).map HelperSample.main = finiteBalancedLaw p := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (measurable_of_countable _) hA, helperLaw_apply,
    ← lintegral_indicator_one hA]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ A
  · have : withTapes d z ⁻¹' (HelperSample.main ⁻¹' A) = univ := eq_univ_of_forall fun _ => hz
    rw [this, measure_univ, indicator_of_mem hz]; rfl
  · have : withTapes d z ⁻¹' (HelperSample.main ⁻¹' A) = ∅ :=
      eq_empty_of_forall_notMem fun _ h => hz h
    rw [this, measure_empty, indicator_of_notMem hz]

/-- A lift whose event and bad set are read from a factor projects to the lift of the factor. -/
lemma lift_factor {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    [Countable X] [Countable Y] [Countable A] [DiscreteMeasurableSpace X]
    [DiscreteMeasurableSpace Y] [DiscreteMeasurableSpace A] (P : Measure X) (g : X → Y)
    (E : Set Y) (bad : Y → Finset A) (d : ℕ) :
    (S20.badAddressLift P (g ⁻¹' E) (fun x => bad (g x)) d).map (fun x => (g x.1,x.2)) =
      S20.badAddressLift (P.map g) E bad d := by
  have hg : Measurable g := measurable_of_countable _
  refine Measure.ext fun B hB => ?_
  have hB' : MeasurableSet ((fun x : X × (Fin d → A) => (g x.1,x.2)) ⁻¹' B) := .of_discrete
  rw [Measure.map_apply (measurable_of_countable _) hB]
  unfold S20.badAddressLift
  rw [Measure.bind_apply hB' (measurable_of_countable _).aemeasurable,
    Measure.bind_apply hB (measurable_of_countable _).aemeasurable]
  unfold S20.conditioned
  rw [lintegral_smul_measure, lintegral_smul_measure, Measure.map_apply hg .of_discrete,
    Measure.restrict_map hg .of_discrete, lintegral_map (measurable_of_countable _) hg]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Measure.map_apply (measurable_of_countable _) hB',
    Measure.map_apply (measurable_of_countable _) hB]
  rfl

theorem HelperLiftMarginal_of : CriticalFK.I01.HelperLiftMarginal := by
  intro c buffers s interval n
  have h := lift_factor (helperLaw c.moment (s n).p) HelperSample.main
    (S20.liftEvent c (mainExperiment c buffers s interval) n)
    (mainBad c buffers (s n) (interval n)) c.moment
  rw [helper_marginal] at h
  exact h

end CriticalFK.P574
