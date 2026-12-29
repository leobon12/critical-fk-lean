import CriticalFK.P977Child
import CriticalFK.P977Good

/-! The ancestor map of a post record at a history-selected time, with its
chart cut to the closed disk. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P977
open S05 S07 P474 P928

/-- The trace of the empty geometry is constant, for all marks. -/
theorem empty_complement (d : MarkedD) (r : ℝ≥0) :
    complementAt d emptyGeometry r = complementAt d emptyGeometry 0 := by
  have h (s : ℝ≥0) : parentTrace d emptyGeometry '' Icc 0 s =
      {value (parentChart d (pt 0))} := by
    have he : parentTrace d emptyGeometry = fun _ => value (parentChart d (pt 0)) := rfl
    rw [he]
    exact (show (Icc (0 : ℝ≥0) s).Nonempty from ⟨0, left_mem_Icc.2 zero_le⟩).image_const _
  rw [complementAt, complementAt, h, h]

theorem empty_target (d : MarkedD) (r : ℝ≥0) :
    targetComponent d emptyGeometry r = targetComponent d emptyGeometry 0 := by
  have h : IsTargetComponent d emptyGeometry r = IsTargetComponent d emptyGeometry 0 := by
    funext U
    simp only [IsTargetComponent, empty_complement d r]
  simp only [targetComponent, h]

theorem seedGeo_bad {p : BranchSeed} (h : ¬ P112.Marks p.1) : seedGeo p = emptyGeometry := by
  have h' : ¬ S44.GoodMarks p.1.1.2 p.1.2 := h
  simp only [seedGeo, S44.geo, S44.signedExploration, S44.signedExplorationFamily, h', ite_false]

/-- The remaining record at any time, for every shaped launch record. -/
theorem remaining_eq {s : LaunchState} (hs : Shaped s) (t : ℝ≥0) :
    s.branch.exploration.remaining t =
      if (t : ℝ≥0∞) < s.branch.exploration.lifetime then
        some (stateAt 2 (stateSeed s).1 (seedGeo (stateSeed s))
          (completeAt 2 (stateSeed s).1 (seedGeo (stateSeed s)) t)) else none := by
  rw [exploration_eq hs]
  rfl

/-- Unconditional apart from the measurability statement `Q13_transport`. -/
theorem post_closed (ht : S44.Q13_transport) (hr : UniversalBranchReader)
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {s : X → LaunchState} (hS : ∀ x, Shaped (s x)) (hs : Readable μ s)
    {t : X → ℝ≥0} (hT : AEMeasurable t μ) :
    JointVersion μ (fun x => ((s x).branch.exploration.remaining (t x)).elim id
      (fun c => (s x).intoAncestor ∘ cl c.chart)) := by
  have hm : AEMeasurable (fun x => (s x).branch.exploration) μ :=
    measurable_exploration.comp_aemeasurable (hs.state hr hS)
  have hgood := target_closed ht hs.1.measurable_mk hT
  have hE : AEMeasurable (fun x => ((s x).branch.exploration.remaining 0).elim
      (fun _ => 0) (fun c => c.chart)) μ :=
    ((MoT.S06P1.measurable_elim _ measurable_postChart).comp
      (measurable_remaining_at 0)).comp_aemeasurable hm
  have hbad := joint_of_closed hE (fun x => by
    rw [remaining_eq (hS x)]
    split_ifs
    · exact target_cont _ (geo_tame _ _ _ _) _
    · exact continuousOn_const)
  have hlife : NullMeasurableSet
      {x | (t x : ℝ≥0∞) < (s x).branch.exploration.lifetime} μ :=
    nullMeasurableSet_lt hT.coe_nnreal_ennreal
      (P114.measurable_lifetime.comp_aemeasurable hm)
  have hmarks : MeasurableSet {x | P112.Marks (hs.1.mk _ x).1} :=
    measurableSet_marks.preimage hs.1.measurable_mk
  refine (joint_ite hlife (hs.2.compose (JointVersion.ite hmarks hgood hbad))
    JointVersion.identity).congr ?_
  filter_upwards [hs.1.ae_eq_mk] with x hx
  rw [remaining_eq (hS x) (t x), remaining_eq (hS x) 0]
  by_cases hl : (t x : ℝ≥0∞) < (s x).branch.exploration.lifetime
  · have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < (s x).branch.exploration.lifetime :=
      lt_of_le_of_lt (by simp) hl
    simp only [hl, h0, ite_true, Option.elim_some, ← hx]
    by_cases hd : P112.Marks (stateSeed (s x)).1
    · have hp : patch (stateSeed (s x)) = stateSeed (s x) := ite_eq_left hd
      simp only [hd, ite_true, patched, ← hx, hp]
      rfl
    · simp only [hd, ite_false, stateAt, seedGeo_bad hd]
      rw [empty_target _ (completeAt _ _ _ (t x)), empty_target _ (completeAt _ _ _ 0)]
  · simp only [hl, ite_false, Option.elim_none]

end CriticalFK.P977
