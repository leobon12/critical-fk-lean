import CriticalFK.P967Primary
import CriticalFK.I01StandardPaths
import CriticalFK.P551Plan
import CriticalFK.K20Tapes

/-! P967: tightness of the actual joint laws from the paths of the single nodes. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P967
open I01

local instance : StandardBorelSpace BlockPayload := by
  unfold blockPayloadMeasurable blockReadoutMeasurable
  infer_instance
local instance : StandardBorelSpace EntryMode := by unfold entryModeMeasurable; infer_instance
local instance : StandardBorelSpace ChartScales := by unfold chartScalesMeasurable; infer_instance
local instance (c : FiniteChartCode) : StandardBorelSpace (ChartCut c) := by
  unfold chartCutMeasurable; infer_instance
instance joint_standard (c : FiniteChartCode) : StandardBorelSpace (BlockJoint c) := by
  unfold blockJointMeasurable; infer_instance
local instance (c : FiniteChartCode) : TopologicalSpace.MetrizableSpace (ChartCut c) := by
  unfold chartCutTopology; infer_instance
instance joint_metrizable (c : FiniteChartCode) :
    TopologicalSpace.MetrizableSpace (BlockJoint c) := by
  unfold blockJointTopology; infer_instance
instance joint_second (c : FiniteChartCode) : SecondCountableTopology (BlockJoint c) := by
  unfold blockJointTopology; infer_instance

/-- The seeds read by a kept disk are seeds of the map (before the head of the central ring is shown). -/
theorem plainSeeds_good (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) (i : ℕ) (hx : Good x.2.1.2) : Good (P2243.plainSeeds c b x P m i) := by
  intro k
  unfold P2243.plainSeeds
  cases actualBlockDisk c b x P m i with
  | none => exact hx _
  | some D =>
    dsimp only
    cases joinedDisk D.filling.2 with
    | none => exact hx _
    | some J =>
      simp only [localizedDiskSeeds]
      split_ifs
      · exact hx _
      · cases translatedLoop D J k.2.2 <;> exact hx _
      · cases translatedBirth D J k.2.1 <;> exact hx _
      · exact hx _

/-- The seeds read by a kept disk have values in [0,1]. -/
theorem blockSeeds_good (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) (i : ℕ) (hx : Good x.2.1.2) : Good (actualBlockSeeds c b x P m i) := by
  intro k
  have h := plainSeeds_good c b x P m i hx k
  rcases K20.seeds_value (c := c) (b := b) (x := x) (P := P) (m := m) i k with e | ⟨r, e⟩
  · rw [e]; exact h
  · rw [e]; exact P2243.shift_mem _ _ h

/-- The three kinds of nodes of a joint sample. -/
abbrev Place (c : FiniteChartCode) :=
  S12.Address ⊕ (Fin c.blocks × ℕ × S12.Address) ⊕ (Option (Fin c.blocks) × ℕ × S12.Address)

def Place.address {c : FiniteChartCode} : Place c → S12.Address
  | .inl a => a
  | .inr (.inl q) => q.2.2
  | .inr (.inr q) => q.2.2

def placeNode {c : FiniteChartCode} (q : Place c) (e : BlockJoint c) : Unit ⊕ S12.PrimaryNode :=
  match q with
  | .inl a => e.1 a
  | .inr (.inl q) => (e.2.1 q.1).2.2 q.2.1 q.2.2
  | .inr (.inr q) => e.2.2.2.2 q.1 q.2.1 q.2.2

def joinPlaces (c : FiniteChartCode) (z : P551.ActualBase c × (Place c → Unit ⊕ S12.PrimaryNode)) :
    BlockJoint c :=
  (fun a => z.2 (.inl a),
    fun b => ((z.1.1 b).1,((z.1.1 b).2,fun q a => z.2 (.inr (.inl (b,q,a))))),
    z.1.2.1,z.1.2.2,fun x i a => z.2 (.inr (.inr (x,i,a))))

theorem placeNode_continuous {c : FiniteChartCode} (q : Place c) : Continuous (placeNode q) := by
  unfold placeNode
  rcases q with a | q | q
  · fun_prop
  · fun_prop
  · fun_prop

theorem joinPlaces_continuous (c : FiniteChartCode) : Continuous (joinPlaces c) := by
  unfold joinPlaces
  fun_prop

theorem actualBase_continuous (c : FiniteChartCode) : Continuous (P551.actualBase c) := by
  unfold P551.actualBase P551.referenceBase
  fun_prop

theorem ActualTight_of (hp1 : PayloadPaths) (hc1 : CutPaths) (hb : P551.ActualBaseTight) :
    P551.ActualTight := by
  intro Ω _ p F hF hp c bound
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have hfin := P551.chartMeasure_finite p c bound
  refine tight_of_parts (finiteChartMeasure p c bound) (finiteJointAt p F c)
    (fun j => ?_) (P551.actualBase c) (actualBase_continuous c) (fun q : Place c => placeNode q)
    placeNode_continuous ?_ (hb Ω p F hF hp c bound) ?_
  · have := hfin j
    exact P574.tight_singleton _
  · intro C S hC hS
    convert (hC.prod (isCompact_univ_pi hS)).image (joinPlaces_continuous c) using 1
    ext e
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(P551.actualBase c e,fun q => placeNode q e), ⟨h1, fun q _ => h2 q⟩, rfl⟩
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      refine ⟨h1, fun q => ?_⟩
      have := h2 q (mem_univ q)
      rcases q with a | q | q <;> exact this
  · intro q
    have hgood : ∀ j, ∀ᵐ z ∂finiteChartMeasure p c bound j, Good (p.finite j z.1).2.1.2 := by
      intro j
      obtain ⟨C, -, hC, hle⟩ := chart_le p c bound
      have h0 : p.law {ω | ¬ Good (p.finite j ω).2.1.2} = 0 := by
        refine ae_iff.1 ((P1311.seed_range hp.1).mono fun ω h k => ?_)
        exact ⟨(h j k).1, (h j k).2.le⟩
      exact ae_iff.2 (le_antisymm ((hle j _).trans (by rw [h0, mul_zero])) zero_le)
    refine held_node _ q.address _ ?_ fun j => ?_
    · rcases q with a | ⟨b, q, a⟩ | ⟨x, i, a⟩
      · exact PrimaryPaths_of Ω p hp c bound a
      · have h1 := hp1 Ω p hp c bound b q.unpair.1 q.unpair.2 a
        simpa only [placeNode, finiteJointAt, actualBlockPair, payload_tree] using h1
      · exact hc1 Ω p hp c bound x i a
    · filter_upwards [hgood j] with z hz S hS
      rcases q with a | ⟨b, q, a⟩ | ⟨x, i, a⟩
      · exact finitePrimary_mem _ hz _ _ _ hS
      · simp only [placeNode, finiteJointAt, actualBlockPair, payload_tree, Place.address] at hS ⊢
        exact diskTree_mem _ _ (blockSeeds_good _ _ _ _ _ _ hz) _ _ _ _ hS
      · simp only [placeNode, finiteJointAt, finiteChartCut, Place.address] at hS ⊢
        cases h : cutEntry c (p.finite j z.1) (p.scale j) z.2 x i with
        | none => exact Or.inl ⟨(), rfl⟩
        | some d =>
          rw [h] at hS
          exact callerTree_mem _ hz _ _ _ _ hS

/-- The whole lemma from the paths alone. -/
theorem Gap6_of_paths (h1 : ReferencePaths) (h2 : PayloadPaths) (h3 : CutPaths) : P551.Gap6 :=
  ⟨ReferenceTight_of h1, ActualTight_of h2 h3⟩

end CriticalFK.P967
