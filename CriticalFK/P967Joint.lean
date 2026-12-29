import CriticalFK.P967Box
import CriticalFK.P967Parts
import CriticalFK.P551Extraction
import CriticalFK.P551Marks
import CriticalFK.P1311Birth
import CriticalFK.I01DefsTreeCharts

/-! P967: `P551.Gap6` from compact containment of the single paths. Proved here: products,
absent nodes, all bounded coordinates of nodes, finitely many scales, maps without a proof of
measurability. The paths of `finitePrimary` need nothing more than `PrimaryLabels`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P967
open I01

/-- Paths of the trees of the reference disks. -/
def ReferencePaths : Prop :=
  ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop →
    ∀ (c : FiniteChartCode) (b : Fin c.blocks) (i k : ℕ) (a : S12.Address),
      Held (fun j => augmentedReferenceLaw c b (P j)) fun j z =>
        nodePath (diskTree (blockDiskAt z.1 i).1 (z.2 i) (P j) (pairAreaUnit (P j)) k a)

/-- Paths of the trees of the actual kept disks, with the seeds of the map inside of them. -/
def PayloadPaths : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    ∀ (c : FiniteChartCode) (bound : ℕ) (b : Fin c.blocks) (i k : ℕ) (a : S12.Address),
      Held (finiteChartMeasure p c bound) fun j z =>
        nodePath (diskTree (blockDiskAt (actualBlockAtom c b (p.finite j z.1) (p.scale j) z.2) i).1
          (actualBlockSeeds c b (p.finite j z.1) (p.scale j) z.2 i) (p.scale j)
          (pairAreaUnit (p.scale j)) k a)

/-- Paths of the actual continuations of the entries of a chart. -/
def CutPaths : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    ∀ (c : FiniteChartCode) (bound : ℕ) (x : Option (Fin c.blocks)) (i : ℕ) (a : S12.Address),
      Held (finiteChartMeasure p c bound) fun j z =>
        nodePath ((finiteChartCut c (p.finite j z.1) (p.scale j) z.2).2.2 x i a)

def PrimaryPaths : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    ∀ (c : FiniteChartCode) (bound : ℕ) (a : S12.Address),
      Held (finiteChartMeasure p c bound) fun j z =>
        nodePath (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)) a)

/-- A node with good seeds lies in a compact set as soon as its path does. -/
theorem held_node {X : Type} [MeasurableSpace X] (μ : ℕ → Measure X) (a : S12.Address)
    (f : ℕ → X → Unit ⊕ S12.PrimaryNode) (h : Held μ fun j x => nodePath (f j x))
    (hg : ∀ j, ∀ᵐ x ∂μ j, ∀ S, nodePath (f j x) ∈ S → f j x ∈ nodeSet a S) : Held μ f := by
  intro η hη
  obtain ⟨S, hS, he⟩ := h η hη
  refine ⟨nodeSet a S, nodeSet_compact a hS, he.mono fun j hj => ?_⟩
  refine (measure_mono_ae ?_).trans hj
  filter_upwards [hg j] with x hx hn hp
  exact hn (hx S hp)

theorem ReferenceTight_of (h : ReferencePaths) (hb : P551.ReferenceBaseTight) :
    P551.ReferenceTight := by
  intro P hP hl F hF c b
  have := P551.augmentedReference_probability c b
  let node : (q : ℕ × S12.Address) → BlockParameter × BlockPayload → Unit ⊕ S12.PrimaryNode :=
    fun q e => e.2.2 q.1 q.2
  refine tight_of_parts (fun j => augmentedReferenceLaw c b (P j))
    (fun j z => (blockParameter z.1 (P j),blockPayload z.1 z.2 (P j) (F j c b)))
    (fun j => ?_) P551.referenceBase ?_ node ?_ ?_ (hb P hP hl F hF c b) ?_
  · let _ : TopologicalSpace.MetrizableSpace (BlockParameter × BlockPayload) :=
      TopologicalSpace.metrizableSpace_of_t3_secondCountable _
    exact P574.tight_singleton _
  · unfold P551.referenceBase
    fun_prop
  · intro q
    fun_prop
  · intro C S hC hS
    let build : P551.ReferenceBase × (ℕ × S12.Address → Unit ⊕ S12.PrimaryNode) →
        BlockParameter × BlockPayload := fun z => (z.1.1,(z.1.2,fun q a => z.2 (q,a)))
    have hc : Continuous build := by fun_prop
    convert (hC.prod (isCompact_univ_pi hS)).image hc using 1
    ext e
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨((e.1,e.2.1),fun q => e.2.2 q.1 q.2), ⟨h1, fun q _ => h2 q⟩, rfl⟩
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, fun q => h2 q (mem_univ q)⟩
  · rintro ⟨q, a⟩
    refine held_node _ a _ ?_ fun j => ?_
    · have h1 := h P hP hl c b q.unpair.1 q.unpair.2 a
      simpa only [node, payload_tree] using h1
    · have := I01.D7_14_actual_of S13.reference_probability c b (P j)
      have h1 : ∀ᵐ u ∂blockSeedsLaw, Good (u q.unpair.1) := by
        have := P551.seeds_probability
        exact (measurePreserving_eval_infinitePi (fun _ : ℕ => seedsLaw)
          q.unpair.1).quasiMeasurePreserving.ae seedsLaw_good
      have h2 : ∀ᵐ z ∂augmentedReferenceLaw c b (P j), Good (z.2 q.unpair.1) := by
        have := P551.blockSeeds_probability
        exact Measure.quasiMeasurePreserving_snd.ae h1
      filter_upwards [h2] with z hz S hS
      simp only [node, payload_tree] at hS ⊢
      exact diskTree_mem _ _ hz _ _ _ _ hS

end CriticalFK.P967
