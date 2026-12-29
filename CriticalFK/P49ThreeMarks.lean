import CriticalFK.P49Sampling
import CriticalFK.P11SamplingKernel
import IGBlueprint.Lib.CurveBorel

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P49

local instance ThreeMarksInstance1 : MetricSpace ST2.Sphere := IGBlueprint.Lib.CurveBorel.sphMetric
local instance ThreeMarksInstance2 : SecondCountableTopology ST2.Sphere :=
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- Evaluation of weak probability measures is measurable, with the Borel
sigma algebra specified in ST2. -/
theorem measurable_probability_coe {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] :
    @Measurable (ProbabilityMeasure E) (Measure E) (borel _) _
      (fun μ => (μ : Measure E)) := by
  let : MeasurableSpace (ProbabilityMeasure E) := borel _
  let : BorelSpace (ProbabilityMeasure E) := ⟨rfl⟩
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    ((BorelSpace.measurable_eq (α := E)).trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed
  intro s hs
  apply UpperSemicontinuous.measurable
  apply upperSemicontinuous_iff_limsup_le.mpr
  intro μ
  exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hs

theorem state_area_measurable :
    Measurable (fun s : ST2.State => (s.2 : Measure ST2.Sphere)) := by
  exact measurable_probability_coe.comp continuous_snd.measurable

/-- This is the actual nested-product kernel in ST2, without replacing it by
another version of independent sampling. -/
theorem threeMarkKernel_measurable :
    Measurable (fun s : ST2.State =>
      (ST2.threeAreaMarks (s.2 : Measure ST2.Sphere)).map (fun p => (s, p))) := by
  let κ : Kernel ST2.State ST2.Sphere := ⟨fun s => s.2, state_area_measurable⟩
  have : IsMarkovKernel κ := ⟨fun s => inferInstanceAs (IsProbabilityMeasure (s.2 : Measure ST2.Sphere))⟩
  let τ := (κ ×ₖ (κ ×ₖ κ)).map (fun p => ![p.1, p.2.1, p.2.2])
  have hm := ((Kernel.deterministic (id : ST2.State → ST2.State) measurable_id) ×ₖ τ).measurable
  convert hm using 1
  funext s
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod]
  congr 1
  simp only [τ, Kernel.map_apply _ P11.measurable_triple, Kernel.prod_apply]
  rfl

theorem threeAreaMarks_probability (μ : Measure ST2.Sphere) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (ST2.threeAreaMarks μ) :=
  (Measure.isProbabilityMeasure_map_iff P11.measurable_triple.aemeasurable).2 inferInstance

theorem stateAndMarks_probability (P : ST2.Law) :
    IsProbabilityMeasure (ST2.stateAndMarks P) := by
  apply isProbabilityMeasure_bind threeMarkKernel_measurable.aemeasurable
  apply Eventually.of_forall
  intro s
  have := threeAreaMarks_probability (s.2 : Measure ST2.Sphere)
  exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2
    inferInstance

theorem measurableSet_distinct :
    MeasurableSet {p : Fin 3 → ST2.Sphere | ST2.DistinctMarks p} := by
  change MeasurableSet {p : Fin 3 → ST2.Sphere | ∀ i j, p i = p j → i = j}
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  simp only [imp_iff_not_or, ofPred_or]
  change MeasurableSet ({p : Fin 3 → ST2.Sphere | p i = p j}ᶜ ∪
    {p : Fin 3 → ST2.Sphere | i = j})
  exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl.union
    (MeasurableSet.const _)


theorem threeAreaMarks_distinct (μ : Measure ST2.Sphere) [IsProbabilityMeasure μ]
    (hμ : ∀ x, μ {x} = 0) : ∀ᵐ p ∂ST2.threeAreaMarks μ, ST2.DistinctMarks p := by
  have hne (x : ST2.Sphere) : ∀ᵐ y ∂μ, x ≠ y := by
    have he : {y : ST2.Sphere | ¬ x ≠ y} = {x} := by ext y; simp [eq_comm]
    rw [ae_iff, he]
    exact hμ x
  have hp : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
      (Eventually.of_forall hne)
  have ha : ∀ᵐ p ∂μ.prod (μ.prod μ),
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 := by
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
    apply Eventually.of_forall
    intro x
    exact (Measure.quasiMeasurePreserving_fst.ae (hne x)).and
      ((Measure.quasiMeasurePreserving_snd.ae (hne x)).and hp)
  apply (ae_map_iff P11.measurable_triple.aemeasurable measurableSet_distinct).mpr
  filter_upwards [ha] with p hp
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem ae_bind_of_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {K : X → Measure Y} (hK : AEMeasurable K P)
    {R : Y → Prop} (hR : MeasurableSet {y | R y})
    (hr : ∀ᵐ x ∂P, ∀ᵐ y ∂K x, R y) : ∀ᵐ y ∂P.bind K, R y := by
  rw [ae_iff]
  change (P.bind K) {y | R y}ᶜ = 0
  rw [Measure.bind_apply hR.compl hK]
  exact (lintegral_congr_ae (hr.mono fun x hx => hx)).trans (by simp)


theorem stateAndMarks_distinct {P : ST2.Law}
    (hP : ∀ᵐ s ∂(P : Measure ST2.State), ∀ x, (s.2 : Measure ST2.Sphere) {x} = 0) :
    ∀ᵐ sp ∂ST2.stateAndMarks P, ST2.DistinctMarks sp.2 := by
  apply ae_bind_of_measurable threeMarkKernel_measurable.aemeasurable
    (measurable_snd measurableSet_distinct)
  filter_upwards [hP] with s hs
  apply (ae_map_iff measurable_prodMk_left.aemeasurable
    (measurable_snd measurableSet_distinct)).mpr
  exact threeAreaMarks_distinct _ hs

end CriticalFK.P49
