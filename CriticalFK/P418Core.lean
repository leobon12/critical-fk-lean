import CriticalFK.P418Near

/-! P418: vertices of the sampled flags are within the mesh of the marks, and E11.22 (p.212), both for the
finite observation of ST4, whose definition contains no open theorem. No hypotheses. -/
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology NNReal ENNReal Classical
namespace CriticalFK.P418
open ST1

/-- The joint law of ST4's finite observation, as a plain image. -/
def finiteLaw (n : ℕ+) (a : ℝ≥0) : Measure ST3.JointWithMesh :=
  (ST4.sampleMeasure n).map (ST4.finiteValue a)

theorem finiteLaw_probability (n : ℕ+) (a : ℝ≥0) : IsProbabilityMeasure (finiteLaw n a) :=
  have := P266.sampleMeasure_probability n
  prob_map (P266.finiteObservablesMeasurable n a).aemeasurable

variable {n : ℕ+}

theorem flag_le_mesh (M : PlanarMap n) (x : MarkTriple M.val) (t : ST1.Flag n) (p q : Triangle) :
    dist (ST4.uniformization M x (flagInclusion M.val t p))
      (ST4.uniformization M x (flagInclusion M.val t q)) ≤ ST4.flagMesh M x := by
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  refine le_trans ?_ (le_csSup (finite_range _).bddAbove ⟨t, rfl⟩)
  exact Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _))
    (mem_range_self p) (mem_range_self q)

theorem vertex_near_mark (s : ST4.Sample n) (i : Fin 3) :
    dist (ST4.uniformization (representative s.1).1 s.2
      (vertexPoint (representative s.1).1.val (S22.sampledVertex s i))) (targetMark i) ≤
      ST4.flagMesh (representative s.1).1 s.2 := by
  obtain ⟨q, hq⟩ := containingFlag_mem (representative s.1).1 (s.2.val i)
  have h1 : targetMark i = ST4.uniformization (representative s.1).1 s.2 (flagInclusion _
      (S22.containingFlag (representative s.1).1 (s.2.val i)) q) := by
    rw [hq]; exact ((ST4.uniformization_spec_of P266.uniformizationExists _ s.2).2 i).symm
  have h2 : vertexPoint (representative s.1).1.val (S22.sampledVertex s i) = flagInclusion _
      (S22.containingFlag (representative s.1).1 (s.2.val i)) (triangleCorner 0) := vertex_on_flag _ _
  rw [h1, h2]
  exact flag_le_mesh _ _ _ _ _

theorem finite_near {b : ℝ} (hb : 0 < b) {C : Set ℝ} (s : ST4.Sample n)
    (h : S22.sampledDistance s / b ∈ C) : ST4.finiteValue b⁻¹.toNNReal s ∈ nearStates C := by
  refine ⟨_, ⟨(S22.sampledVertex s 0, S22.sampledVertex s 1), rfl⟩, vertex_near_mark s 0,
    vertex_near_mark s 1, ?_⟩
  have e : ((b⁻¹.toNNReal * (graphDistance (representative s.1).1.val (S22.sampledVertex s 0)
      (S22.sampledVertex s 1) : ℝ≥0) : ℝ≥0) : ℝ) = S22.sampledDistance s / b := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (inv_pos.mpr hb).le, div_eq_inv_mul]; rfl
  rw [← e] at h
  exact h

theorem sampled_le (n : ℕ+) {b : ℝ} (hb : 0 < b) {C : Set ℝ} (hC : IsClosed C) :
    (S22.sampledDistanceLaw n).map (fun y => y / b) C ≤ finiteLaw n b⁻¹.toNNReal (nearStates C) := by
  have hq : Measurable fun y : ℝ => y / b := measurable_id.div_const _
  have := ST3.jointState_polish
  have e1 : (S22.sampledDistanceLaw n).map (fun y => y / b) C =
      ST1.sampleMeasure n {s | S22.sampledDistance s / b ∈ C} := by
    rw [Measure.map_apply hq hC.measurableSet]
    exact Measure.map_apply (sampledDistance_measurable n) (hq hC.measurableSet)
  have e2 : finiteLaw n b⁻¹.toNNReal (nearStates C) =
      ST4.sampleMeasure n {s | ST4.finiteValue b⁻¹.toNNReal s ∈ nearStates C} :=
    Measure.map_apply (P266.finiteObservablesMeasurable n _) (nearStates_closed hC).measurableSet
  rw [e1, e2]
  exact measure_mono (μ := ST4.sampleMeasure n) fun x hx => finite_near hb x hx

theorem target_le {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) (c : ℝ≥0)
    {C : Set ℝ} (hC : IsClosed C) : S22.targetJointMeasure D c (nearStates C) ≤
      (S22.targetDistanceLaw D).map (fun z => (c : ℝ) * z) C := by
  have := ST3.jointState_polish
  have hm : Measurable fun z : ℝ => (c : ℝ) * z := measurable_const.mul measurable_id
  have hpos := target_pos hD
  rw [targetDistanceLaw_eq, ae_map_iff (markDistance_measurable hD).aemeasurable measurableSet_Ioi]
    at hpos
  have hS : MeasurableSet {x : ST2.State | (c : ℝ) * markDistance D x ∈ C} :=
    markDistance_measurable hD (hm hC.measurableSet)
  have e1 : S22.targetJointMeasure D c (nearStates C) = ((ST2.Pcrit : Measure ST2.State).prod
      (ST3.cle4Law : Measure ST3.LoopCollection)) {x | S22.targetObservation D c x ∈ nearStates C} :=
    Measure.map_apply (targetObservation_measurable hD c) (nearStates_closed hC).measurableSet
  have e2 : (S22.targetDistanceLaw D).map (fun z => (c : ℝ) * z) C =
      (ST2.Pcrit : Measure ST2.State) {x | (c : ℝ) * markDistance D x ∈ C} := by
    rw [Measure.map_apply hm hC.measurableSet]
    exact Measure.map_apply (markDistance_measurable hD) (hm hC.measurableSet)
  rw [e1, e2, ← (measurePreserving_fst (μ := (ST2.Pcrit : Measure ST2.State))
    (ν := (ST3.cle4Law : Measure ST3.LoopCollection))).measure_preimage hS.nullMeasurableSet]
  refine measure_mono_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpos] with x hx hxB
  exact target_near x hx.le hxB

theorem moving_limit {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D)
    (b : ℕ → ℝ) (s : ℕ → ℕ) (c : ℝ≥0) (hb : ∀ n, 0 < b n)
    (hw : S03.WeakLimit (fun k => finiteLaw ⟨s k + 1, Nat.succ_pos _⟩ (b (s k))⁻¹.toNNReal)
      (S22.targetJointMeasure D c)) :
    S03.WeakLimit (fun k => (S22.sampledDistanceLaw ⟨s k + 1, Nat.succ_pos _⟩).map
      (fun y => y / b (s k))) ((S22.targetDistanceLaw D).map (fun z => (c : ℝ) * z)) := by
  have := ST3.jointState_polish
  let _ : MetricSpace ST3.JointState := TopologicalSpace.metrizableSpaceMetric ST3.JointState
  have ht := target_probability hD
  have hT := targetObservation_measurable hD c
  let P : ℕ → ProbabilityMeasure ST3.JointWithMesh := fun k =>
    ⟨finiteLaw ⟨s k + 1, Nat.succ_pos _⟩ (b (s k))⁻¹.toNNReal, finiteLaw_probability _ _⟩
  let Q : ProbabilityMeasure ST3.JointWithMesh :=
    ⟨S22.targetJointMeasure D c, prob_map hT.aemeasurable⟩
  have hPQ : Tendsto P atTop (𝓝 Q) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hw.2.2
  have hq (k : ℕ) : Measurable fun y : ℝ => y / b (s k) := measurable_id.div_const _
  have hm : Measurable fun z : ℝ => (c : ℝ) * z := measurable_const.mul measurable_id
  let P' : ℕ → ProbabilityMeasure ℝ := fun k =>
    ⟨(S22.sampledDistanceLaw ⟨s k + 1, Nat.succ_pos _⟩).map (fun y => y / b (s k)),
      have := sampledDistanceLaw_probability ⟨s k + 1, Nat.succ_pos _⟩
      prob_map (hq k).aemeasurable⟩
  let Q' : ProbabilityMeasure ℝ :=
    ⟨(S22.targetDistanceLaw D).map (fun z => (c : ℝ) * z),
      prob_map hm.aemeasurable⟩
  have key : Tendsto P' atTop (𝓝 Q') := by
    refine tendsto_of_forall_isClosed_limsup_le' fun C hC => ?_
    have hB := nearStates_closed hC
    have h1 (k : ℕ) : (P' k : Measure ℝ) C ≤ (P k : Measure ST3.JointWithMesh) (nearStates C) :=
      sampled_le ⟨s k + 1, Nat.succ_pos _⟩ (hb (s k)) hC
    have h2 : (Q : Measure ST3.JointWithMesh) (nearStates C) ≤ (Q' : Measure ℝ) C :=
      target_le hD c hC
    exact (limsup_le_limsup (Eventually.of_forall h1)).trans
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hPQ hB).trans h2)
  exact ⟨fun k => (inferInstance : IsFiniteMeasure (P' k : Measure ℝ)),
    (inferInstance : IsFiniteMeasure (Q' : Measure ℝ)),
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp key⟩

#print axioms moving_limit
end CriticalFK.P418
