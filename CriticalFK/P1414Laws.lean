import CriticalFK.P545Read
import CriticalFK.P545Push
import CriticalFK.P02LocalMetric

/-! The common target law supplied by the earlier ordinary surface companion. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1414
open I01

theorem weighted_pair_fst {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A)
    {f : A → B} {g : A → C} (hf : Measurable f) (hg : Measurable g)
    {w : B → ℝ≥0∞} (hw : Measurable w) :
    ((μ.map (fun a => (f a, g a))).withDensity (fun v => w v.1)).map Prod.fst =
      (μ.map f).withDensity w := by
  rw [P545.map_withDensity_comp μ (d := fun v : B × C => w v.1)
    (hf.prodMk hg) (hw.comp measurable_fst),
    Measure.map_map measurable_fst (hf.prodMk hg),
    P545.map_withDensity_comp _ hf hw]
  rfl

/-- The density and surface input are common to the entire countable family. -/
theorem target_law_family (hcomp : OrdinarySurfaceCompanion)
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (x : ∀ n, OrdinaryData (Ω n)) (hx : ∀ n, IsOrdinaryExtraction (x n))
    (n : ℕ) :
    (x n).law.map (fun ω => markedTarget ((x n).limit ω) ((x n).height ω)) =
      (x 0).law.map (fun ω => markedTarget ((x 0).limit ω) ((x 0).height ω)) := by
  obtain ⟨Ω', ms, y, r, w, -, hy, hw, heq⟩ := hcomp Ω x 1 (fun _ => 0) hx
  letI := ms
  have hm (e : ℕ) : Measurable fun ω =>
      markedTarget ((x e).limit ω) ((x e).height ω) :=
    P545.markedTarget_measurable.comp ((hx e).2.2.2.1.prodMk (hx e).2.2.2.2.1)
  have hym (e : ℕ) : Measurable fun ω =>
      markedTarget ((y e).sphere ω) ((y e).height ω) :=
    P545.markedTarget_measurable.comp ((hy e).1.1.2.1.prodMk (hy e).1.1.2.2.1)
  have he (e : ℕ) :
      (x e).law.map (fun ω => markedTarget ((x e).limit ω) ((x e).height ω)) =
        ((y e).primary.law.map (fun ω =>
          markedTarget ((y e).sphere ω) ((y e).height ω))).withDensity w := by
    have h := congrArg (Measure.map Prod.fst) (heq e).2.2
    rw [Measure.map_map measurable_fst
      ((hm e).prodMk (P545.ordinaryProfiles_measurable (hx e) 1 0)),
      weighted_pair_fst _ (hym e) (P545.surfacePassage_measurable (hy e).2.2.1 .marks) hw] at h
    exact h
  rw [he n, he 0]
  congr 1
  rw [(hy n).2.2.2.1]
  apply Measure.map_congr
  filter_upwards [(hy n).2.2.2.2] with ω hω
  have hp := congrArg (fun v : SurfaceInput => v.2.1) hω
  exact congrArg (fun p : S09.SphereMarked × ℝ => markedTarget p.1 p.2) hp

/-- Metric readout in the prescribed marked chart. -/
def targetMetric (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (v : MarkedTarget) : P02.Distance prototypeChart.1 :=
  S02.localMetric ξ D prototypeChart.1
    (restrictField prototypeChart.1 (shift (ST2.localField 2 v.1.1.1) v.2.2))

theorem targetMetric_measurable (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (hD : ST2.IsCriticalDG ξ D) : Measurable (targetMetric ξ D) := by
  have hf : Measurable fun v : MarkedTarget => ST2.localField 2 v.1.1.1 :=
    (P11.measurable_localField 2).comp (continuous_fst.measurable.comp measurable_fst.fst)
  exact ((P02.L2_10_of.2 ξ D hD).1.measurable _).comp
    ((Lib.N2_3R.measurable_restrictField le_top).comp
      (Lib.N25_2.measurable_shiftMap.comp (hf.prodMk (by fun_prop))))

theorem targetMetric_ordinary {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (ω : Ω) :
    targetMetric ξ D (markedTarget (x.limit ω) (x.height ω)) = x.metric ξ D ω := by
  simp [targetMetric, markedTarget, gaugeTarget, OrdinaryData.metric,
    OrdinaryData.field, OrdinaryData.state]

theorem metric_measurable {Ω : Type} [MeasurableSpace Ω]
    {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) :
    Measurable (x.metric ξ D) := by
  have h := (targetMetric_measurable ξ D hD).comp
    (P545.markedTarget_measurable.comp (hx.2.2.2.1.prodMk hx.2.2.2.2.1))
  simpa only [Function.comp_def, targetMetric_ordinary] using h

/-- All members of a countable family have exactly the same metric law. -/
theorem metric_law_family (hcomp : OrdinarySurfaceCompanion)
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (x : ∀ n, OrdinaryData (Ω n)) (hx : ∀ n, IsOrdinaryExtraction (x n))
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) (n : ℕ) :
    (x n).law.map ((x n).metric ξ D) = (x 0).law.map ((x 0).metric ξ D) := by
  have h := congrArg (Measure.map (targetMetric ξ D)) (target_law_family hcomp Ω x hx n)
  have hm (e : ℕ) : Measurable fun ω =>
      markedTarget ((x e).limit ω) ((x e).height ω) :=
    P545.markedTarget_measurable.comp ((hx e).2.2.2.1.prodMk (hx e).2.2.2.2.1)
  rw [Measure.map_map (targetMetric_measurable ξ D hD) (hm n),
    Measure.map_map (targetMetric_measurable ξ D hD) (hm 0)] at h
  simpa only [Function.comp_def, targetMetric_ordinary] using h

end CriticalFK.P1414
