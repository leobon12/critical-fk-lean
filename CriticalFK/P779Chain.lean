import CriticalFK.P170Span
import CriticalFK.P189Borel
import CriticalFK.P207ValidRecords
import InteractingSLE.Foundations.Measure.AnalyticUniversal

/-! P779: the law of the shapes of the chain is finite, and almost every shape is the
normalized map of a loop. Nothing is assumed about the loop law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P779
open S08

/-- The normalized Campbell slice has mass at most one, for every loop law. -/
instance finite_shape (ν : Measure ST3.LoopCollection) : IsFiniteMeasure (chainShapeLaw ν) := by
  refine ⟨?_⟩
  unfold chainShapeLaw
  simp only [Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_snd MeasurableSet.univ,
    preimage_univ]
  exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top

/-- A shape whose map is the normalized map of some loop. -/
def Coming (a : ChainShape) : Prop := ∃ L : ST3.Loop, a.1 = normalizedMap L

instance polishMap : PolishSpace InteriorMap := LQGMetric.polishSpace_continuousMap _ _

theorem uComing : LQGMetric.UMeasurableSet {a : ChainShape | Coming a} := by
  let := P12.loop_complete
  let := P12.loop_secondCountable
  have h : {a : ChainShape | Coming a} = (fun x : ST3.ParametrizedLoop × ℝ × ℝ =>
      ((normalizedMap (ST3.loopOf x.1), x.2) : ChainShape)) '' univ := by
    ext a
    constructor
    · rintro ⟨⟨f⟩, h⟩
      exact ⟨(f, a.2), mem_univ _, Prod.ext h.symm rfl⟩
    · rintro ⟨x, -, rfl⟩
      exact ⟨_, rfl⟩
  rw [h]
  exact LQGMetric.UMeasurableSet.image ((P170.measurable_normalizedMap.comp
    (ST3.loopOf_continuous.measurable.comp measurable_fst)).prodMk measurable_snd) MeasurableSet.univ

/-- Every measurable set which no normalized map of a loop enters is null. -/
theorem shape_null (ν : Measure ST3.LoopCollection) {A : Set ChainShape} (hA : MeasurableSet A)
    (h : ∀ a ∈ A, ¬ Coming a) : chainShapeLaw ν A = 0 := by
  have h0 : chainCampbell ν (Prod.snd ⁻¹' A) = 0 := by
    rw [P170.chainCampbell_eq, Measure.bind_apply (measurable_snd hA)
      P170.measurable_chainKernel.aemeasurable]
    refine (lintegral_congr fun Γ => ?_).trans lintegral_zero
    rw [P170.chainKernel, Measure.sum_apply _ (measurable_snd hA)]
    refine ENNReal.tsum_eq_zero.2 fun i => ?_
    simp only
    split_ifs
    · rw [Measure.dirac_apply' _ (measurable_snd hA)]
      let y : ChainShape := (normalizedMap (ST3.occurrenceLoop i),
        loopSpan (ST3.occurrenceLoop i), nextDrop Γ (ST3.occurrenceLoop i))
      have hy : (logRadius (ST3.occurrenceLoop i), y) ∉ (Prod.snd ⁻¹' A : Set (ℝ × ChainShape)) :=
        fun hi => h y hi ⟨ST3.occurrenceLoop i, rfl⟩
      exact indicator_of_notMem hy (1 : ℝ × ChainShape → ℝ≥0∞)
    · rfl
  unfold chainShapeLaw
  simp only [Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_snd hA]
  exact mul_eq_zero_of_right _ (Measure.absolutelyContinuous_of_le Measure.restrict_le_self h0)

/-- **Almost every shape comes from a loop.** -/
theorem ae_coming (ν : Measure ST3.LoopCollection) : ∀ᵐ a ∂chainShapeLaw ν, Coming a := by
  obtain ⟨A, hs, mA, he⟩ :=
    (uComing (chainShapeLaw ν) inferInstance).compl.exists_measurable_subset_ae_eq
  rw [ae_iff]
  exact (measure_congr he).symm.trans (shape_null ν mA fun a ha => hs ha)

end CriticalFK.P779
