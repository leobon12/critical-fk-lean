import CriticalFK.P661Cylinder

/-! P661: what the joint clause reads from a tree is a Borel function, continuous at a tree whose paths do not jump at the chosen times;
the survival events are Borel. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S12 I01

instance sum_borel {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α]
    [BorelSpace β] : BorelSpace (α ⊕ β) := ⟨by
  refine le_antisymm (fun s hs => ?_) (MeasurableSpace.generateFrom_le fun s hs => ?_)
  · have h := measurableSet_sum_iff.1 hs
    have hl : @MeasurableSet _ (borel (α ⊕ β)) (Sum.inl '' (Sum.inl ⁻¹' s)) := by
      letI : MeasurableSpace (α ⊕ β) := borel _
      haveI : BorelSpace (α ⊕ β) := ⟨rfl⟩
      exact Topology.IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.2 h.1
    have hr : @MeasurableSet _ (borel (α ⊕ β)) (Sum.inr '' (Sum.inr ⁻¹' s)) := by
      letI : MeasurableSpace (α ⊕ β) := borel _
      haveI : BorelSpace (α ⊕ β) := ⟨rfl⟩
      exact Topology.IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.2 h.2
    rw [(Set.image_preimage_inl_union_image_preimage_inr s).symm]
    exact @MeasurableSet.union _ (borel _) _ _ hl hr
  · exact measurableSet_sum_iff.2 ⟨(hs.preimage continuous_inl).measurableSet, (hs.preimage continuous_inr).measurableSet⟩⟩

theorem coord_measurable (t : ℝ≥0) (i : Fin 2) : Measurable fun w : SidePath => w t i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable.comp (GMCTilings.CadlagPath.measurable_eval t)

/-- Survival is tested at the end and at countably many times. -/
theorem survival_iff (h : ℝ≥0) (δ M : ℝ) (w : SidePath) : S08.CompactSurvival h δ M w ↔
    (∀ i : Fin 2, w h i ∈ Icc δ M) ∧ ∀ n : ℕ, TopologicalSpace.denseSeq ℝ≥0 n < h → ∀ i : Fin 2, w (TopologicalSpace.denseSeq ℝ≥0 n) i ∈ Icc δ M := by
  constructor
  · intro H
    exact ⟨fun i => ⟨(H h le_rfl i).1, (H h le_rfl i).2.1⟩, fun n hn i => ⟨(H _ hn.le i).1, (H _ hn.le i).2.1⟩⟩
  rintro ⟨h1, h2⟩ t ht i
  have hc := cadlag_scalar w i
  have hd := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have a1 : w t i ∈ Icc δ M := by
    rcases ht.eq_or_lt with rfl | ht
    · exact h1 i
    refine isClosed_Icc.mem_of_frequently_of_tendsto (b := 𝓝[>] t) ?_ (hc.1 t)
    rw [frequently_iff]
    intro U hU
    obtain ⟨c, hc1, hc2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht).1 hU
    obtain ⟨_, ⟨n, rfl⟩, h3, h4⟩ := hd.exists_between (lt_min hc1 ht)
    exact ⟨_, hc2 ⟨h3, h4.trans_le (min_le_left _ _)⟩, h2 n (h4.trans_le (min_le_right _ _)) i⟩
  refine ⟨a1.1, a1.2, fun h0 => ?_⟩
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have a2 : Function.leftLim (fun s => w s i) t ∈ Icc δ M := by
    refine isClosed_Icc.mem_of_frequently_of_tendsto (b := 𝓝[<] t) ?_ (hc.tendsto_nhdsLT_leftLim t)
    rw [frequently_iff]
    intro U hU
    obtain ⟨c, hc1, hc2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0).1 hU
    obtain ⟨_, ⟨n, rfl⟩, h3, h4⟩ := hd.exists_between hc1
    exact ⟨_, hc2 ⟨h3, h4⟩, h2 n (h4.trans_le ht) i⟩
  exact a2

theorem survival_borel (h : ℝ≥0) (δ M : ℝ) : MeasurableSet {w : SidePath | S08.CompactSurvival h δ M w} := by
  have hs : ∀ t i, MeasurableSet {w : SidePath | w t i ∈ Icc δ M} := fun t i => coord_measurable t i measurableSet_Icc
  have e : {w : SidePath | S08.CompactSurvival h δ M w} = (⋂ i, {w : SidePath | w h i ∈ Icc δ M}) ∩
      ⋂ n : ℕ, ⋂ _ : TopologicalSpace.denseSeq ℝ≥0 n < h, ⋂ i, {w : SidePath | w (TopologicalSpace.denseSeq ℝ≥0 n) i ∈ Icc δ M} := by
    ext w
    simp only [mem_ofPred_eq, survival_iff, mem_inter_iff, mem_iInter]
  rw [e]
  exact (MeasurableSet.iInter fun i => hs _ i).inter (.iInter fun n => .iInter fun _ => .iInter fun i => hs _ i)

/-- The area coordinate; 0 at an absent slot. -/
def areaRead : Unit ⊕ PrimaryNode → ℝ≥0∞ := Sum.elim (fun _ => 0) fun v => v.2.2.2.2.2.1
/-- The first length at a fixed time; 0 at an absent slot. -/
def timeRead (t : ℝ≥0) : Unit ⊕ PrimaryNode → ℝ := Sum.elim (fun _ => 0) fun v => v.2.2.2.2.2.2.1 t 0
def cylRead (k : ℕ) (h : ℝ≥0) : Unit ⊕ PrimaryNode → Unit ⊕ CylinderNode k := Sum.elim (fun _ => .inl ()) fun v => .inr (nodeCylinder k h v)

theorem areaRead_measurable : Measurable areaRead := measurable_const.sumElim (by fun_prop)
theorem timeRead_measurable (t : ℝ≥0) : Measurable (timeRead t) :=
  measurable_const.sumElim ((coord_measurable t 0).comp (by fun_prop : Measurable fun v : PrimaryNode => v.2.2.2.2.2.2.1))

theorem cylRead_measurable (k : ℕ) (h : ℝ≥0) : Measurable (cylRead k h) := by
  refine measurable_const.sumElim (measurable_inr.comp ?_)
  have h1 : Measurable fun v : PrimaryNode => cylinderPath v.2.2.2.2.2.2.1 h :=
    P444.measurable_cylinderPath.comp ((by fun_prop : Measurable fun v : PrimaryNode => v.2.2.2.2.2.2.1).prodMk measurable_const)
  unfold nodeCylinder
  exact (by fun_prop : Measurable fun v : PrimaryNode => v.1).prodMk ((by fun_prop : Measurable fun v : PrimaryNode => v.2.1).prodMk
    ((by fun_prop : Measurable fun v : PrimaryNode => v.2.2.1).prodMk ((by fun_prop : Measurable fun v : PrimaryNode => v.2.2.2.1).prodMk
    ((by fun_prop : Measurable fun v : PrimaryNode => v.2.2.2.2.2.1).prodMk (h1.prodMk
    ((Measurable.of_eval fun i => by fun_prop).prodMk (Measurable.of_eval fun i => by fun_prop)))))))

section cont
variable {v : PrimaryNode} {t : ℝ≥0}

theorem eval_continuousAt {x : SidePath} (h : ContinuousAt (fun s => x s) t) : ContinuousAt (fun w : SidePath => w t) x :=
  tendsto_of_seq_tendsto fun _ hu => tendsto_eval hu h
theorem cylinder_continuousAt {x : SidePath} (h : ContinuousAt (fun s => x s) t) : ContinuousAt (fun w : SidePath => cylinderPath w t) x :=
  tendsto_of_seq_tendsto fun _ hu => tendsto_cylinder hu h

theorem path_continuous : Continuous fun v : PrimaryNode => v.2.2.2.2.2.2.1 := by fun_prop

theorem areaRead_continuousAt : ContinuousAt areaRead (.inr v) := by
  refine Topology.IsOpenEmbedding.inr.continuousAt_iff.1 ?_
  exact (by fun_prop : Continuous fun v : PrimaryNode => v.2.2.2.2.2.1).continuousAt

theorem timeRead_continuousAt (h : ContinuousAt (fun s => v.2.2.2.2.2.2.1 s) t) : ContinuousAt (timeRead t) (.inr v) := by
  refine Topology.IsOpenEmbedding.inr.continuousAt_iff.1 ?_
  have h1 : ContinuousAt (fun v : PrimaryNode => v.2.2.2.2.2.2.1 t) v :=
    ContinuousAt.comp (f := fun v : PrimaryNode => v.2.2.2.2.2.2.1) (eval_continuousAt h) path_continuous.continuousAt
  exact (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt.comp h1

theorem cylRead_continuousAt (k : ℕ) (h : ContinuousAt (fun s => v.2.2.2.2.2.2.1 s) t) : ContinuousAt (cylRead k t) (.inr v) := by
  refine Topology.IsOpenEmbedding.inr.continuousAt_iff.1 ?_
  refine continuous_inr.continuousAt.comp ?_
  have h1 : ContinuousAt (fun v : PrimaryNode => cylinderPath v.2.2.2.2.2.2.1 t) v :=
    ContinuousAt.comp (f := fun v : PrimaryNode => v.2.2.2.2.2.2.1) (cylinder_continuousAt h) path_continuous.continuousAt
  unfold nodeCylinder
  exact (by fun_prop : Continuous fun v : PrimaryNode => v.1).continuousAt.prodMk
    ((by fun_prop : Continuous fun v : PrimaryNode => v.2.1).continuousAt.prodMk
    ((by fun_prop : Continuous fun v : PrimaryNode => v.2.2.1).continuousAt.prodMk
    ((by fun_prop : Continuous fun v : PrimaryNode => v.2.2.2.1).continuousAt.prodMk
    ((by fun_prop : Continuous fun v : PrimaryNode => v.2.2.2.2.2.1).continuousAt.prodMk (h1.prodMk
    ((by fun_prop : Continuous fun (v : PrimaryNode) (i : Fin k) => v.2.2.2.2.2.2.2.1 i).continuousAt.prodMk
    (by fun_prop : Continuous fun (v : PrimaryNode) (i : Fin k) => v.2.2.2.2.2.2.2.2 i).continuousAt))))))

end cont

end CriticalFK.P661
