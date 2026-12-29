import CriticalFK.P1819Borel
import CriticalFK.P967Disks

/-! P1819: if the finite axes converge along the sample to a Borel function of tree and marks, this is the axes of the limit cut. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1819
open S08 I01 P1153 P1159 P1651

local instance : StandardBorelSpace ChartScales := by unfold chartScalesMeasurable; infer_instance

section one
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

/-- The axes as a continuous coordinate of the joint readings. -/
def axesCoordinate (c : FiniteChartCode) : C(BlockJoint c, ChartScales) := ⟨fun q => q.2.2.1, continuous_snd.snd.fst⟩

/-- If the finite axes converge to C(tree, marks), these are the limit axes. -/
theorem axes_eq {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (hb : IsSurfaceBlocks κ x T F L) (c : FiniteChartCode)
    (C : S12.PrimaryInput × MosaicMarks → ChartScales) (hC : Measurable C)
    (hlim : ∀ bound, ∀ᵐ z ∂limitChartMeasure x.primary c bound,
      Tendsto (fun j => finiteScales c (x.primary.finite j z.1) (x.primary.scale j) z.2) atTop (𝓝 (C ((x.primary.limit z.1).tree, z.2)))) :
    ∀ᵐ z ∂allChartMeasure x.primary c, (L.cut c z).1 = C ((x.primary.limit z.1).tree, z.2) := by
  have hx := hb.1
  have hF := hb.2.2.2.1
  have hA := hb.2.2.2.2.2.1
  have hS := hb.2.2.2.2.2.2
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hB := hA.2.2 c bound
  have mr : Measurable fun r : SurfaceInput × MosaicMarks => C (r.1.1, r.2) := hC.comp (measurable_fst.fst.prodMk measurable_snd)
  exact P599.Cut.identify_joint (J := BlockJoint c) (R := MarkedReading)
    (μ := x.primary.law.prod mosaicMarkLaw)
    (E := finiteChartEvent x.primary c bound) (S := stableChartEvent x.primary c bound)
    (G := finiteJointAt x.primary F c) (F := limitJointAt x.primary L c) (r := markedReading x T)
    (fun z hz => hz) hB.1 hB.2.1 hB.2.2.1 (axesCoordinate c) measurable_snd.snd.fst
    (fun r => C (r.1.1.1, r.1.2)) (mr.comp measurable_fst)
    (P599.Cut.finiteJoint_measurable P967.cut_borel P967.readout_borel κ x hx F hF c)
    (P599.Cut.limitJoint_measurable κ x hx L hA.1 hA.2.1 c)
    (mr.comp_aemeasurable (P599.Cut.markedInput_aemeasurable κ x hx)) (hlim bound) (hS c bound)

end one

/-- `reader` for two lists of scales. -/
theorem reader_two (c : FiniteChartCode) {P P' : ℕ → ℝ} (hP : Tendsto P atTop atTop) (hP' : Tendsto P' atTop atTop) {B : Set S12.PrimaryInput}
    (hB : MeasurableSet B) (hg : ∀ t ∈ B, TreeGood t ∧ Apart t) : ∃ Φ : S12.PrimaryInput × MosaicMarks → ChartScales, Measurable Φ ∧
      (∀ q : Data, Sound c B P q → Tendsto (fun j => finiteScales c (q.1 j) (P j) q.2.2) atTop (𝓝 (Φ q.2))) ∧
      ∀ q : Data, Sound c B P' q → Tendsto (fun j => finiteScales c (q.1 j) (P' j) q.2.2) atTop (𝓝 (Φ q.2)) := by
  obtain ⟨Φ, hΦ, h⟩ := reader c (Q := fun b => bif b then P else P') (fun b => by cases b; exacts [hP', hP]) hB hg
  exact ⟨Φ, hΦ, h true, h false⟩

end CriticalFK.P1819
