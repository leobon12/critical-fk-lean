import CriticalFK.P38HeightTree

/-! The canonical nested-loop reader is unchanged by a simultaneous shift
of the field and physical boundary height. Its law is independent of the
constant boundary height, before any geometry assumption is added. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38

theorem heightCompatible_readout {U : Window} {c d : ℝ} {k : Fld U}
    (hh : ∀ s, ActiveNode U c k s →
      HeightCompatible d (nodeState U c k s).1 (nodeState U c k s).2
        (restrictField (nodeState U c k s).1 k)) :
    nestingCollectionReader U (c + d) (fieldHeightEquiv U d k) =
      nestingCollectionReader U c k := by
  unfold nestingCollectionReader selectedLoopCollection selectedLoopMeasure
  apply congrArg P13.recoverCollection
  apply congrArg Measure.sum
  funext s
  have hs := heightCompatible_tree hh s
  by_cases ha : s ≠ [] ∧ ActiveNode U c k s
  · have hb : s ≠ [] ∧ ActiveNode U (c + d) (fieldHeightEquiv U d k) s :=
      ⟨ha.1, hs.1.2 ha.2⟩
    rw [if_pos hb, if_pos ha]
    have he := congrArg Prod.fst (hs.2 ha.2)
    simp only [nestingLoopReader, he]
  · have hb : ¬ (s ≠ [] ∧ ActiveNode U (c + d) (fieldHeightEquiv U d k) s) :=
      fun hb => ha ⟨hb.1, hs.1.1 hb.2⟩
    rw [if_neg hb, if_neg ha]

theorem s43_nestingReader_heightShift (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c d : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c),
      nestingCollectionReader U (c + d) (fieldHeightEquiv U d k) =
        nestingCollectionReader U c k :=
  (s43_ae_node_heightCompatible h hU c d).mono fun _ hk => heightCompatible_readout hk

theorem s43_nestingReader_law_independent_height (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    (gffLaw U (fun _ => c)).map (nestingCollectionReader U c) =
      (gffLaw U (fun _ => 0)).map (nestingCollectionReader U 0) := by
  have hs := s43_nestingReader_heightShift h hU 0 c
  have hmap := gff_map_fieldHeightEquiv (LQGMetric.zbAdmissible_of_isBounded hU.2) 0 c
  simp only [zero_add] at hs hmap
  rw [← hmap, Measure.map_map (measurable_nestingCollectionReader_at h.1 hU.2 c)
    (fieldHeightEquiv U c).measurable]
  exact Measure.map_congr hs

#print axioms heightCompatible_readout
#print axioms s43_nestingReader_heightShift
#print axioms s43_nestingReader_law_independent_height

end CriticalFK.P38
