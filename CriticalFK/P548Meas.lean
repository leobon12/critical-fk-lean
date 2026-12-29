import CriticalFK.P548Rigid
import CriticalFK.P02LocalMetric
import CriticalFK.P368Upper

/-! P548: the readings of rigidity form a universally measurable set of pairs (field, profiles). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

/-- Curves which violate the upper reading of the test n. -/
def badCurves (O : Window) (C : ℝ≥0) (n : ℕ) : Set ((P02.Distance O × Prof) × C(unitInterval, O)) :=
  {z | (∃ s t, z.2 s ≠ z.2 t) ∧ P02.curveLength z.1.1 z.2 < ∞ ∧ (∀ k, (tests n k).Accepts (onSphere z.2)) ∧
    (C : ℝ≥0∞) * P02.curveLength z.1.1 z.2 < (z.1.2 n).2}

theorem accepts_measurable (O : Window) (n k : ℕ) :
    IsOpen {γ : C(unitInterval, O) | (tests n k).Accepts (onSphere γ)} := by
  obtain ⟨o1, o2, o3⟩ := P502.tests_open n k
  let e : C(O, ST1.Sphere) := ⟨fun z => pt (z : ℂ), (ptO_openEmbedding O).continuous⟩
  let p : C(ℝ, unitInterval) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
  have hc : Continuous fun γ : C(unitInterval, O) => (e.comp γ).comp p :=
    (ContinuousMap.continuous_precomp p).comp (ContinuousMap.continuous_postcomp e)
  exact (P502.accepts_open (tests n k) o1 o2 o3).preimage hc

theorem badCurves_measurable (O : Window) (C : ℝ≥0) (n : ℕ) : MeasurableSet (badCurves O C n) := by
  have hl : Measurable fun z : (P02.Distance O × Prof) × C(unitInterval, O) => P02.curveLength z.1.1 z.2 := by
    have h := P368.measurable_sampleLength (O := O)
      (measurable_fst : Measurable (Prod.fst : P02.Distance O × Prof → P02.Distance O))
    exact h
  have hv : Measurable fun z : (P02.Distance O × Prof) × C(unitInterval, O) => (z.1.2 n).2 :=
    ((measurable_pi_apply n).comp measurable_fst.snd).snd
  have h1 : MeasurableSet {z : (P02.Distance O × Prof) × C(unitInterval, O) | ∃ s t, z.2 s ≠ z.2 t} :=
    measurable_snd P368.isOpen_nonconstant.measurableSet
  have h2 : MeasurableSet {z : (P02.Distance O × Prof) × C(unitInterval, O) | ∀ k, (tests n k).Accepts (onSphere z.2)} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun k => measurable_snd (accepts_measurable O n k).measurableSet
  exact h1.inter ((measurableSet_lt hl measurable_const).inter (h2.inter (measurableSet_lt (hl.const_mul _) hv)))

theorem portDistance_measurable (O : Window) (n k : ℕ) (h : 1 < (testCode n).1.length) :
    Measurable fun d : P02.Distance O => portDistance O d n k h := by
  refine measurable_of_Iio fun a => ?_
  have : (fun d : P02.Distance O => portDistance O d n k h) ⁻¹' Iio a =
      ⋃ (x : O) (_ : pt x ∈ (tests n k).port ⟨0,zero_lt_one.trans h⟩) (y : O) (_ : pt y ∈ (tests n k).port ⟨1,h⟩),
        {d | d (x,y) < a} := by
    ext d
    simp only [portDistance, mem_preimage, mem_Iio, iInf_lt_iff, mem_iUnion, mem_setOf_eq]
  rw [this]
  exact (isOpen_iUnion fun x => isOpen_iUnion fun _ => isOpen_iUnion fun y => isOpen_iUnion fun _ =>
    isOpen_lt (ContinuousEvalConst.continuous_eval_const (x,y)) continuous_const).measurableSet

theorem lowerRead_measurable (O : Window) (C : ℝ≥0) :
    MeasurableSet {z : P02.Distance O × Prof | LowerRead O z.1 C z.2} := by
  unfold LowerRead
  simp only [setOf_forall]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun h => MeasurableSet.iInter fun k => ?_
  exact measurableSet_le (((portDistance_measurable O n k h).comp measurable_fst).const_mul _)
    ((measurable_pi_apply n).comp measurable_snd).fst

/-- The set of pairs (field on O, profiles) which read as rigid with factor C. -/
def rigidSet (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (O : Window) (C : ℝ≥0) : Set (Fld O × Prof) :=
  {z | Reads O C (S02.localMetric ξ D O z.1) z.2}

theorem rigidSet_null {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) (O : Window) (C : ℝ≥0)
    (μ : Measure (Fld O × Prof)) [IsFiniteMeasure μ] : NullMeasurableSet (rigidSet ξ D O C) μ := by
  have hM := (P02.L2_10_of.2 ξ D hD).1.measurable O
  have hm : Measurable fun z : Fld O × Prof => (S02.localMetric ξ D O z.1,z.2) := (hM.comp measurable_fst).prodMk measurable_snd
  have e : rigidSet ξ D O C = (⋂ (n) (_ : Inside O n) (_ : Plain n),
      (Prod.fst '' ((fun z : (Fld O × Prof) × C(unitInterval, O) => ((S02.localMetric ξ D O z.1.1,z.1.2),z.2)) ⁻¹'
        badCurves O C n))ᶜ) ∩ (fun z : Fld O × Prof => (S02.localMetric ξ D O z.1,z.2)) ⁻¹' {z | LowerRead O z.1 C z.2} := by
    ext z
    simp only [rigidSet, Reads, UpperRead, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_image, mem_preimage]
    refine and_congr_left fun _ => forall₃_congr fun n hn _ => ?_
    constructor
    · rintro h ⟨⟨z', γ⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
      exact absurd (h γ h1 h2 h3) (not_le.2 h4)
    · intro h γ h1 h2 h3
      by_contra h4
      exact h ⟨(z,γ), ⟨h1, h2, h3, not_le.1 h4⟩, rfl⟩
  rw [e]
  refine NullMeasurableSet.inter (NullMeasurableSet.iInter fun n => NullMeasurableSet.iInter fun _ => NullMeasurableSet.iInter fun _ => ?_)
    (hm (lowerRead_measurable O C)).nullMeasurableSet
  exact (P368.null_projection μ (((hm.comp measurable_fst).prodMk measurable_snd) (badCurves_measurable O C n))).compl

/-- A Borel part of full measure. -/
theorem exists_borel {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : Set X} (hR : NullMeasurableSet R μ)
    (h : ∀ᵐ z ∂μ, z ∈ R) : ∃ R' ⊆ R, MeasurableSet R' ∧ ∀ᵐ z ∂μ, z ∈ R' := by
  obtain ⟨R', h1, h2, h3⟩ := hR.exists_measurable_subset_ae_eq
  exact ⟨R', h1, h2, by filter_upwards [h, h3.mem_iff] with z a b using b.2 a⟩

end CriticalFK.P548
