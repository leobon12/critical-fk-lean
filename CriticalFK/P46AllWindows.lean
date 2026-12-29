import CriticalFK.P46Internal
import CriticalFK.P46Pasting

/-! Simultaneous internalization on the probability spaces used for sampling. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open P02 S02

theorem ae_diskRestrictions
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (M : MetricRule)
    (hM : LocalMetricSystem ξ D M)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (h : Ω → Fld U) (hac : LocallyAC U P h) :
    ∀ᵐ ω ∂P, DiskRestrictions M (h ω) (M U (h ω)) := by
  apply ae_all_iff.mpr
  intro r
  by_cases hp : 0 < r.2.2
  · by_cases hc : Metric.closedBall (diskCenter r) (r.2.2 : ℝ) ⊆ (U : Set ℂ)
    · have hRU : diskWindow r ≤ U := fun _ hz => hc (Metric.ball_subset_closedBall hz)
      filter_upwards [hM.restriction P U (diskWindow r) hRU h hac] with ω hω
      exact fun _ _ x y => (hω x y).symm
    · exact Eventually.of_forall fun _ _ hc' => (hc hc').elim
  · exact Eventually.of_forall fun _ hp' => (hp hp').elim

/-- One event works for every open subwindow, with no compactness restriction. -/
theorem simultaneous_internalization
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (M : MetricRule)
    (hM : LocalMetricSystem ξ D M)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (h : Ω → Fld U) (hac : LocallyAC U P h) :
    ∀ᵐ ω ∂P, IsLocalLengthMetric (M U (h ω)) ∧
      ∀ V : Window, ∀ hVU : V ≤ U, ∀ x y : V,
        M V (restrictField V (h ω)) (x, y) =
          internalDistance (M U (h ω)) {z | z.1 ∈ points V}
            (windowInclusion hVU x) (windowInclusion hVU y) := by
  filter_upwards [hM.local_length P U h hac, ae_diskRestrictions ξ D M hM P U h hac,
    hM.simultaneous_pasting P U h hac] with ω hl hr hp
  exact ⟨hl, fun V hVU x y => (hp V hVU x y).trans
    (chainDistance_eq_internal hVU M (h ω) (M U (h ω)) hl hr x y)⟩

theorem finiteMarks_simultaneous_internalization
    (h10 : S02.L2_10) (h9 : S01.P2_9)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) (n : ℕ) :
    ∀ᵐ sp ∂stateAndFiniteMarks n,
      ∀ V : Window, ∀ hVU : V ≤ S01.sampledPlaneWindow, ∀ x y : V,
        localMetric ξ D V (restrictField V (ST2.localField 2 sp.1.1)) (x, y) =
          internalDistance (localMetric ξ D S01.sampledPlaneWindow
            (restrictField S01.sampledPlaneWindow (ST2.localField 2 sp.1.1)))
            {z | z.1 ∈ points V} (windowInclusion hVU x) (windowInclusion hVU y) := by
  have he := simultaneous_internalization ξ D (localMetric ξ D) (h10.2 ξ D hD).1
    (ST2.Pcrit : Measure ST2.State) S01.sampledPlaneWindow
    (fun s => restrictField S01.sampledPlaneWindow (ST2.localField 2 s.1))
    (sampledPlane_locallyAC h10 h9)
  rw [← stateAndFiniteMarks_map_fst n] at he
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable he] with sp hsp V hVU x y
  simpa only [restrictField_restrict hVU le_top] using hsp.2 V hVU x y

end CriticalFK.P46
