import CriticalFK.P492Addresses
import CriticalFK.P492SplitArea

/-! Countable, measurable tests for the spherical size of every cell. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

theorem measurable_ext_joint : Measurable (fun p : S07.ClosureMap × ℂ => ext p.1 p.2) := by
  let s : Set (S07.ClosureMap × ℂ) := {p | p.2 ∈ Metric.closedBall 0 1}
  have hs : MeasurableSet s := measurable_snd Metric.isClosed_closedBall.measurableSet
  have hf : Measurable (fun p : s => p.val.1 (⟨p.val.2, p.property⟩ : S07.ClosedDisk)) := by
    apply Continuous.measurable
    exact continuous_eval.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  exact hf.dite measurable_const hs

theorem measurable_chart_joint (hT : IsDiskTree T) {d : ℕ} (a : Addr d) :
    Measurable (fun p : Ω × ℂ => chart T a p.1 p.2) := by
  induction d with
  | zero => exact measurable_snd
  | succ d ih =>
    have hf : Measurable (fun p : Ω × ℂ => T.shut p.1 a.1) :=
      (ContinuousMap.measurable_iff_eval.2 (hT.2.2.2.2.1 a.1)).comp measurable_fst
    exact measurable_ext_joint.comp (hf.prodMk
      ((ih a.2).comp (((hT.2.2.2.1 a.1).comp measurable_fst).prodMk measurable_snd)))

theorem measurable_chart_eval (hT : IsDiskTree T) {d : ℕ} (a : Addr d)
    {z : Ω → ℂ} (hz : Measurable z) : Measurable (fun ω => chart T a ω (z ω)) :=
  (measurable_chart_joint hT a).comp (measurable_id.prodMk hz)

def SmallCells (T : TreeSpace Ω) (d : ℕ) (η : ℝ) (ω : Ω) : Prop :=
  ∀ a : Addr d, 0 < scale T a ω → ∀ i j : ℕ,
    dist (OnePoint.some (chart T a ω (TopologicalSpace.denseSeq S07.ClosedDisk i)) : ST3.Sphere)
      (OnePoint.some (chart T a ω (TopologicalSpace.denseSeq S07.ClosedDisk j))) ≤ η

theorem smallCells_measurable (hT : IsDiskTree T) (d : ℕ) (η : ℝ) :
    MeasurableSet {ω | SmallCells T d η ω} := by
  unfold SmallCells
  simp only [setOf_forall]
  apply MeasurableSet.iInter fun a => ?_
  have hm (i j : ℕ) : MeasurableSet {ω |
      dist (OnePoint.some (chart T a ω (TopologicalSpace.denseSeq S07.ClosedDisk i)) : ST3.Sphere)
        (OnePoint.some (chart T a ω (TopologicalSpace.denseSeq S07.ClosedDisk j))) ≤ η} := measurableSet_le
    ((OnePoint.continuous_coe.measurable.comp (measurable_chart_eval hT a measurable_const)).dist
      (OnePoint.continuous_coe.measurable.comp (measurable_chart_eval hT a measurable_const)))
    (measurable_const (a := η))
  convert (measurableSet_lt (measurable_const (a := (0 : ℝ))) (measurable_scale hT a)).compl.union
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => hm i j) using 1
  ext ω
  simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_iInter, imp_iff_not_or]

theorem smallCells_dist {d : ℕ} {η : ℝ} {ω : Ω} (hG : Her T d ω)
    (h : SmallCells T d η ω) : ∀ C ∈ cells T d ω, ∀ u ∈ C, ∀ v ∈ C,
      dist (OnePoint.some u : ST3.Sphere) (OnePoint.some v) ≤ η := by
  intro C hC u hu v hv
  rw [cells_eq hG] at hC
  obtain ⟨a, ha, rfl⟩ := hC
  obtain ⟨u, hu, rfl⟩ := hu
  obtain ⟨v, hv, rfl⟩ := hv
  let f : S07.ClosedDisk → ST3.Sphere := fun z => OnePoint.some (chart T a ω z)
  have hf : Continuous f := OnePoint.continuous_coe.comp
    (continuousOn_iff_continuous_restrict.1 (continuousOn_chart hG a ha))
  have hd := TopologicalSpace.denseRange_denseSeq S07.ClosedDisk
  have hpair : ∀ u v : S07.ClosedDisk, dist (f u) (f v) ≤ η := by
    intro u v
    refine hd.induction_on (p := fun z => dist (f z) (f v) ≤ η) u
      (isClosed_le (hf.dist continuous_const) continuous_const) ?_
    intro i
    refine hd.induction_on (p := fun z => dist (f (TopologicalSpace.denseSeq S07.ClosedDisk i)) (f z) ≤ η) v
      (isClosed_le (continuous_const.dist hf) continuous_const) ?_
    intro j
    exact h a ((scale_pos_iff T a ω).2 ha) i j
  exact hpair ⟨u, hu⟩ ⟨v, hv⟩

theorem smallCells_of_dist {d : ℕ} {η : ℝ} {ω : Ω} (hG : Her T d ω)
    (h : ∀ C ∈ cells T d ω, ∀ u ∈ C, ∀ v ∈ C,
      dist (OnePoint.some u : ST3.Sphere) (OnePoint.some v) ≤ η) : SmallCells T d η ω := by
  intro a ha i j
  have hC : chart T a ω '' Metric.closedBall 0 1 ∈ cells T d ω := by
    rw [cells_eq hG]
    exact ⟨a, (scale_pos_iff T a ω).1 ha, rfl⟩
  exact h _ hC
    _ ⟨_, (TopologicalSpace.denseSeq S07.ClosedDisk i).property, rfl⟩
    _ ⟨_, (TopologicalSpace.denseSeq S07.ClosedDisk j).property, rfl⟩

theorem cells_refine {e d : ℕ} (hed : e ≤ d) {ω : Ω} (hG : Her T d ω) :
    ∀ C ∈ cells T d ω, ∃ B ∈ cells T e ω, C ⊆ B := by
  induction e generalizing d ω with
  | zero => intro C hC; exact ⟨_, rfl, cells_subset hG C hC⟩
  | succ e ih =>
    cases d with
    | zero => omega
    | succ d =>
      rintro C ⟨j, hj, C', hC', rfl⟩
      obtain ⟨B, hB, hs⟩ := ih (by omega) (hG.2 j) C' hC'
      exact ⟨_, ⟨j, hj, B, hB, rfl⟩, image_mono hs⟩

theorem mesh_smallCells {ω : Ω} (hG : ∀ d, Her T d ω)
    (hm : ∀ ε > 0, ∃ d, ∀ K ∈ cells T d ω, Metric.diam K < ε)
    {η : ℝ} (hη : 0 < η) : ∃ d, SmallCells T d η ω := by
  have hc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
    (OnePoint.continuous_coe.continuousOn : ContinuousOn (OnePoint.some : ℂ → ST3.Sphere) _)
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.1 hc η hη
  obtain ⟨d, hd⟩ := hm δ hδ
  refine ⟨d, smallCells_of_dist (hG d) ?_⟩
  intro C hC u hu v hv
  exact (hclose u (cells_subset (hG d) C hC hu) v (cells_subset (hG d) C hC hv)
    ((Metric.dist_le_diam_of_mem ((Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : ℂ) 1)).subset
      (cells_subset (hG d) C hC)) hu hv).trans_lt (hd C hC))).le

#print axioms mesh_smallCells
end CriticalFK.P492
