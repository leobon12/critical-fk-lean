import CriticalFK.P1641Hits

/-! P1641: the comparison charts of the copy are Borel and have the old laws. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1641
open I01 P557

theorem coordinate_copy (P : ℕ → ℝ) (ν : Measure Rec) (e : Rec) (j : ℕ) :
    primaryCoordinate (copy P ν).primary e j = homeo (e.1 j).2 := by
  ext w
  rw [P539.coordinate_eq]
  refine (P539.unif_eq (e.1 j).1 _).symm.trans ?_
  change P539.unif (e.1 j).1 ((P539.unif (e.1 j).1).symm (homeo (e.1 j).2 w)) = _
  exact Homeomorph.apply_symm_apply _ _

theorem homeo_eq (c : Charts) (w : ST1.Sphere) : homeo c w =
    if (∀ z, app c.2 (app c.1 z) = z) ∧ ∀ z, app c.1 (app c.2 z) = z then app c.1 w else w := by
  unfold homeo
  split_ifs <;> rfl

theorem pairOf_homeo_measurable : Measurable fun c : Charts => pairOf (homeo c) := by
  have h1 (z : ST1.Sphere) : Measurable fun c : ChartStage => app c z :=
    (app_continuous.comp (continuous_id.prodMk continuous_const)).measurable
  refine Measurable.prodMk ?_ ?_
  · refine (ContinuousMap.measurable_iff_eval (X := ST1.Sphere) (Y := ST1.Sphere)).2 fun z => ?_
    change Measurable fun c : Charts => homeo c z
    simp only [homeo_eq]
    exact Measurable.ite inverse_measurableSet ((h1 z).comp measurable_fst) measurable_const
  · refine (ContinuousMap.measurable_iff_eval (X := ST1.Sphere) (Y := ST1.Sphere)).2 fun z => ?_
    change Measurable fun c : Charts => (homeo c).symm z
    exact homeo_symm_measurable.comp (measurable_id.prodMk measurable_const)

theorem copy_charts (P : ℕ → ℝ) (ν : Measure Rec) : HasMeasurableCharts (copy P ν).primary := by
  intro j
  have h := pairOf_homeo_measurable.comp (stage_measurable j).snd
  simp only [coordinate_copy]
  exact ⟨h.fst,h.snd⟩

theorem chartStage_record {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (P : ℕ → ℝ) (ν : Measure Rec) (j : ℕ) (ω : Ω) :
    chartStage (copy P ν) j (record x ω) = chartStage x j ω := by
  have h : primaryCoordinate (copy P ν).primary (record x ω) j = primaryCoordinate x.primary ω j := by
    rw [coordinate_copy]; exact homeo_pairOf _
  refine ContinuousMap.ext fun z => ?_
  change primaryCoordinate (copy P ν).primary (record x ω) j z = _
  rw [h]; rfl

end CriticalFK.P1641
