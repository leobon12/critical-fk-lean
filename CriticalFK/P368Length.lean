import CriticalFK.P368Lower
import CriticalFK.P368Codes
import CriticalFK.P372Measurable
import IGBlueprint.Lib.N36_3NullAnalytic
import LQGMetric.Prob.PolishContinuousMap

/-! P368. Budgets of coded instructions, the length as a function of metric and curve, and
projections of Borel sets are measurable. No hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P368
open S17

/-- Written out by hand: the automatic search does not end here. -/
instance code_countable (O : Window) : Countable (Code O) := by
  have h1 : Countable (TopologicalSpace.countableBasis O) :=
    (TopologicalSpace.countable_countableBasis O).to_subtype
  have h2 : Countable (BasisCode O) := @Finset.countable _ h1
  have h3 : ∀ k : ℕ, Countable (Fin k → BasisCode O) := fun k =>
    @instCountableForallOfFinite _ _ _ fun _ => h2
  exact @instCountableSigma _ _ _ fun k => @instCountableProd _ _ (h3 (k + 1)) (h3 k)

variable {Ω : Type*} {O : Window} {W : ℕ → Type*}

/-! ### Measurability -/

theorem measurable_portBudget [MeasurableSpace Ω] {E : PassageData Ω O W}
    (hE : MeasurableReader E) (c : Code O) :
    Measurable fun ω => upperPortBudget E ω (decode c) := by
  unfold upperPortBudget
  refine Measurable.limsup fun j => ?_
  have := hE.1 j
  exact Measurable.iInf fun w => P372.measurable_iInf_prop (hE.2.1 j w)
    (P372.measurable_iInf_prop (measurable_draw hE j w (isOpen_follows c).measurableSet)
      (measurable_cost hE j w))

/-- Length is lower semicontinuous in the metric and the curve together. -/
theorem length_measurable :
    Measurable fun z : P02.Distance O × C(unitInterval, O) => P02.curveLength z.1 z.2 := by
  refine LowerSemicontinuous.measurable ?_
  unfold P02.curveLength
  refine lowerSemicontinuous_iSup fun n => lowerSemicontinuous_iSup fun t =>
    lowerSemicontinuous_iSup fun _ => lowerSemicontinuous_iSup fun _ =>
    lowerSemicontinuous_iSup fun _ => Continuous.lowerSemicontinuous ?_
  refine continuous_finsetSum _ fun i _ => ?_
  have hc : ∀ s : unitInterval, Continuous fun z : P02.Distance O × C(unitInterval, O) => z.2 s :=
    fun s => (continuous_eval_const s).comp continuous_snd
  exact Continuous.eval continuous_fst ((hc _).prodMk (hc _))

instance window_polish (O : Window) : PolishSpace O := O.isOpen.polishSpace

instance curve_polish (O : Window) : PolishSpace C(unitInterval, O) :=
  LQGMetric.polishSpace_continuousMap _ _

/-- Projections of Borel sets are measurable after completion. -/
theorem null_projection [MeasurableSpace Ω] [StandardBorelSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    {B : Set (Ω × Y)} (hB : MeasurableSet B) : NullMeasurableSet (Prod.fst '' B) μ := by
  let := upgradeStandardBorel Ω
  exact IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic μ
    (hB.analyticSet_image measurable_fst)

theorem measurable_insert {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {L : A × B → ℝ≥0∞} (hL : Measurable L) {D : Ω → A} (hD : Measurable D) :
    Measurable fun z : Ω × B => L (D z.1, z.2) :=
  hL.comp ((hD.comp measurable_fst).prodMk measurable_snd)

end CriticalFK.P368
