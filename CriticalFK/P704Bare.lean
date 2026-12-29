import CriticalFK.P704Readable
import CriticalFK.P704Gauge

/-! P704. Measurability of bare maps and labels; the passage values of the uniformized finite map are read by the bare map. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P704
open I01

theorem bareOf_measurable : Measurable bareOf :=
  P191.measurable_sigma_out _ fun k => (P191.measurable_sigma_in k).comp (measurable_fst.comp measurable_fst)

theorem mainBlue_measurable : Measurable mainBlue := by
  refine P191.measurable_sigma_out _ fun k => ?_
  have : Measurable fun s : ST1.Sample (ST4.size k) => (s.1 : ST1.F (ST4.size k)) :=
    P191.measurable_sigma_out _ fun c => measurable_const
  exact (measurable_from_top (f := fun c : ST1.F (ST4.size k) =>
    let M := ST1.representative c
    let even := fun a : ℝ => min a (1 - a)
    sInf {a | ∃ L : ST1.Interface M.1.val M.2, a = S03.blueArea M L ∧
      ∀ L' : ST1.Interface M.1.val M.2, even (S03.blueArea M L') ≤ even a})).comp this

theorem finite_measurable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    (j : ℕ) : Measurable (x.primary.finite j) := by
  cases κ with
  | free => exact (hx.1.1.1.2.1 j).2.1
  | unit n => exact (hx.1.2.2.1 j).1

theorem height_measurable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    Measurable x.height := by
  cases κ with
  | free => exact hx.1.2.2.1
  | unit n => exact hx.2.2.2.1

section Surface
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
include hx

theorem bare_measurable (j : ℕ) : Measurable (bare x j) := bareOf_measurable.comp (finite_measurable hx j)

theorem mainLimit_measurable : Measurable (mainLimit x) :=
  Measurable.limsup fun j => mainBlue_measurable.comp (bare_measurable hx j)

theorem label_measurable (g : ReadChart) : Measurable (label g x) :=
  (((P589.gaugeTarget_measurable g).comp (P589.surface_core κ x hx).2.2.1.fst).prodMk (height_measurable hx)).prodMk
    (mainLimit_measurable hx)

end Surface

/-- Passage values of a bare map; the seeds are not read. -/
def barePassage (T : ℝ) (q k : ℕ) (b : Bare) : ℝ≥0∞ :=
  ⨅ w : WalkCode, ⨅ _ : w.Valid ((b.2,fun _ => 0) : FiniteSample b.1) ∧
    (tests q k).Reads (walkPoint ((b.2,fun _ => 0) : FiniteSample b.1) w), ENNReal.ofReal ((w.steps.length : ℝ) / T)

theorem barePassage_measurable (T : ℝ) (q k : ℕ) : Measurable (barePassage T q k) := by
  refine P191.measurable_sigma_out _ fun n => ?_
  have hm : Measurable fun s : ST1.Sample (ST4.size n) => ((s,fun _ => 0) : FiniteSample n) :=
    measurable_id.prodMk measurable_const
  exact Measurable.iInf fun w => P502.measurable_iInf_prop (hm (P502.read_measurableSet w q k)) measurable_const

theorem finite_passage {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (a j q k : ℕ) (ω : Ω) :
    (surfaceValues .finite x T j ω a q k).1 = barePassage (T.passage a j) q k (bare x j ω) := by
  have e (z : ST1.Sphere) : surfaceMap .finite x ω j z = z := by simp [surfaceMap, stageMap_finite]
  change (⨅ w : {w : WalkCode // w.Valid (surfaceStage x ω j).2 ∧ (tests q k).Reads fun t =>
    surfaceMap .finite x ω j (walkPoint (surfaceStage x ω j).2 w t)}, ENNReal.ofReal ((w.1.steps.length : ℝ) / T.passage a j)) = _
  simp only [e, iInf_subtype]
  rfl

end CriticalFK.P704
