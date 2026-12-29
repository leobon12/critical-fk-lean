import CriticalFK.P39Trace
import CriticalFK.P613Count
import CriticalFK.P613Depth
import CriticalFK.P38RoundDisks
import IGBlueprint.Lib.N7_3OnePass

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P613
open ST3 S49

theorem nest_spec (H : S43.NestedDisk) : S43.IsNestedCLE4In (S43.disk 1) nestP := by
  apply Classical.epsilon_spec
  simpa only [P38.onSphere_roundWindow] using
    (H.1 (P38.roundWindow 1) (P38.roundWindow_boundedDisk (by norm_num))).exists

theorem nest_ae (H : S43.NestedDisk) {P : LoopCollection → Prop}
    (hP : ∀ W : Window, S43.BoundedDisk W → onSphere W = S43.disk 1 →
      ∀ h : Fld W, ∀ Γ : LoopCollection,
        S43.IsNestedReadout W 0 h Γ → Γ.IsSimpleDisjoint → P Γ) :
    ∀ᵐ Γ ∂nest, P Γ := by
  obtain ⟨W, hW, he, F, hF, hmap, hr⟩ := nest_spec H
  letI : StandardBorelSpace LoopCollection := P39.collection_standardBorel
  letI : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
  letI := P202.isProbability_gff (P202.admissible_of_dirichlet (Or.inl hW)) 0
  change ∀ᵐ Γ ∂(nestP : Measure LoopCollection), P Γ
  rw [← hmap]
  apply Lib.N7_3OnePass.ae_map_of_ae hF
  exact hr.mono fun h hh => hP W hW he h (F h) hh.1 hh.2

theorem nest_counting_partition (H : S43.NestedDisk) :
    ∀ᵐ Γ ∂nest, Γ.IsSimpleDisjoint ∧
      counting around Γ = Measure.sum (fun n => counting (aroundAt n) Γ) := by
  apply nest_ae H
  intro W hW _ h Γ hr hs
  exact ⟨hs, counting_partition Γ (readout_finite_depth hr hW.2)⟩

#print axioms nest_counting_partition
end CriticalFK.P613
