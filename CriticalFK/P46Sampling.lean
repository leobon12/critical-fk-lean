import CriticalFK.P46Triples
import CriticalFK.P48SamplingKernel
import CriticalFK.P11ProbabilityVersion
import CriticalFK.S02StatementsSphere
import CriticalFK.S01StatementsLocalLaws

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P46
open ST2 S02

theorem measurable_state_first : Measurable (fun s : State => s.1) :=
  continuous_fst.measurable

theorem measurable_state_second : Measurable (fun s : State => s.2) :=
  continuous_snd.measurable

theorem measurable_finiteSampleKernel (n : ℕ) :
    Measurable (S01.sampleKernel n (fun s : State => (s.2 : Measure Sphere))) := by
  letI := TopologicalSpace.metrizableSpaceMetric Sphere
  let ν : State → ProbabilityMeasure (Fin n → Sphere) :=
    fun s => probabilityVersion (S01.iidSamples n (s.2 : Measure Sphere))
  have hv (s : State) : (ν s : Measure (Fin n → Sphere)) =
      S01.iidSamples n (s.2 : Measure Sphere) := P48.probabilityVersion_coe _
  have hm : Measurable fun s => (ν s : Measure (Fin n → Sphere)) := by
    simpa only [hv, Function.comp_def] using
      (P48.measurable_iidSamples n).comp measurable_state_second
  change Measurable (fun s : State =>
    (S01.iidSamples n (s.2 : Measure Sphere)).map (fun p => (s, p)))
  simpa only [hv] using P48.measurable_append ν hm

theorem stateAndFiniteMarks_probability (n : ℕ) :
    IsProbabilityMeasure (stateAndFiniteMarks n) := by
  apply isProbabilityMeasure_bind (measurable_finiteSampleKernel n).aemeasurable
  apply Eventually.of_forall
  intro s
  exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2
    (P48.iidSamples_probability n (s.2 : Measure Sphere))

theorem standardMarks_injective : Function.Injective standardMarks := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simpa [standardMarks, pt, pole] using h

theorem trackedPoint_injective {n : ℕ} {p : Fin n → Sphere}
    (hp : Function.Injective p) (ha : ∀ i, p i ∉ range standardMarks) :
    Function.Injective (trackedPoint p) := by
  intro i j hij
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
  · simp only [trackedPoint, dif_pos hi, dif_pos hj] at hij
    have he := congrArg Fin.val (standardMarks_injective hij)
    exact Fin.ext he
  · simp only [trackedPoint, dif_pos hi, dif_neg hj] at hij
    exact (ha _ ⟨_, hij⟩).elim
  · simp only [trackedPoint, dif_neg hi, dif_pos hj] at hij
    exact (ha _ ⟨_, hij.symm⟩).elim
  · simp only [trackedPoint, dif_neg hi, dif_neg hj] at hij
    have he := congrArg Fin.val (hp hij)
    apply Fin.ext
    dsimp at he
    omega

theorem measurable_trackedPoint {n : ℕ} (i : Fin (3 + n)) :
    Measurable (fun p : Fin n → Sphere => trackedPoint p i) := by
  unfold trackedPoint
  split
  · exact measurable_const
  · exact measurable_pi_apply _

theorem measurableSet_tracked_injective (n : ℕ) :
    MeasurableSet {p : Fin n → Sphere | Function.Injective (trackedPoint p)} := by
  change MeasurableSet {p : Fin n → Sphere | ∀ i j, trackedPoint p i = trackedPoint p j → i = j}
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  simp only [imp_iff_not_or, ofPred_or]
  exact (measurableSet_eq_fun (measurable_trackedPoint i)
    (measurable_trackedPoint j)).compl.union (MeasurableSet.const _)

theorem finiteSamples_tracked_distinct {μ : Measure Sphere} [IsProbabilityMeasure μ]
    (ha : ∀ x, μ {x} = 0) (n : ℕ) :
    ∀ᵐ p ∂S01.iidSamples n μ, Function.Injective (trackedPoint p) := by
  letI := TopologicalSpace.metrizableSpaceMetric Sphere
  have hm : μ (range standardMarks) = 0 := by
    rw [← iUnion_singleton_eq_range]
    exact measure_iUnion_null fun i => ha (standardMarks i)
  filter_upwards [P48.iidSamples_distinct μ ha n,
    P48.iidSamples_avoid μ n (range standardMarks) hm] with p hp ht
  exact trackedPoint_injective hp ht

theorem stateAndFiniteMarks_distinct (h : S01.P2_9) (n : ℕ) :
    ∀ᵐ sp ∂stateAndFiniteMarks n, Function.Injective (trackedPoint sp.2) := by
  apply P11.ae_bind_of_measurable (measurable_finiteSampleKernel n).aemeasurable
    (measurable_snd (measurableSet_tracked_injective n))
  have ha := h.2.1
  filter_upwards [ha.equals_nu, ha.no_atoms] with s hs ht
  apply (ae_map_iff measurable_prodMk_left.aemeasurable
    (measurable_snd (measurableSet_tracked_injective n))).mpr
  apply finiteSamples_tracked_distinct
  intro x
  change (s.2 : Measure Sphere) {x} = 0
  rw [← hs]
  exact ht x

theorem C2_15_sample_measurable_of (h : CriticalFK.S01.P2_9) :
    CriticalFK.S02.C2_15_sample_measurable := by
  intro n
  have hd := stateAndFiniteMarks_distinct h n
  refine ⟨stateAndFiniteMarks_probability n, hd, ?_⟩
  intro t ht
  apply aemeasurable_normalizing_recoordinate
    (fun sp : State × (Fin n → Sphere) => sp.1.1)
    (fun sp i => trackedPoint sp.2 (t i))
    (measurable_state_first.comp measurable_fst)
    (Measurable.of_eval fun i => (measurable_trackedPoint (t i)).comp measurable_snd)
  exact hd.mono fun _ hsp => hsp.comp ht

end CriticalFK.P46

#print axioms CriticalFK.P46.C2_15_sample_measurable_of
