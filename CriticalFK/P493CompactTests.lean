import CriticalFK.P493AreaEvent
import CriticalFK.S48DefsNear
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import IGBlueprint.Lib.N4_6CompactInverse

/-! Compact tests used to encode the spatial part of a frame. -/
noncomputable section
open Set MeasureTheory Topology TopologicalSpace
open scoped ENNReal Classical
namespace CriticalFK.P493

theorem isClosed_exists_compact {Z K : Type*} [TopologicalSpace Z] [TopologicalSpace K]
    [CompactSpace K] {P : Z → K → Prop} (h : IsClosed {p : Z × K | P p.1 p.2}) :
    IsClosed {z | ∃ k, P z k} := by
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext z
  simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]

theorem closedDisc_closed : IsClosed S48.closedDisc :=
  ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed

section CompactRange
variable {K X : Type*} [TopologicalSpace K] [CompactSpace K] [MetricSpace X]

def compactRange (f : C(K, X)) : Closeds X := ⟨range f, (isCompact_range f.continuous).isClosed⟩

theorem compactRange_lipschitz : LipschitzWith 1 (compactRange (K := K) (X := X)) := by
  intro f g
  simp only [ENNReal.coe_one, one_mul]
  apply Metric.hausdorffEDist_le_of_mem_edist
  · rintro _ ⟨z, rfl⟩
    refine ⟨g z, ⟨z, rfl⟩, ?_⟩
    simpa only [edist_dist] using ENNReal.ofReal_le_ofReal (ContinuousMap.dist_apply_le_dist z)
  · rintro _ ⟨z, rfl⟩
    refine ⟨f z, ⟨z, rfl⟩, ?_⟩
    simpa only [edist_dist, dist_comm] using ENNReal.ofReal_le_ofReal
      (ContinuousMap.dist_apply_le_dist (f := f) (g := g) z)

theorem continuous_compactRange : Continuous (compactRange (K := K) (X := X)) :=
  compactRange_lipschitz.continuous

end CompactRange

section Spatial
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [LocallyCompactSpace K]
open S48 ST3

theorem isOpen_boundary_test (ε : ℝ) :
    IsOpen {p : C(K, Sphere) × Sphere | ∀ z, p.1 z ∈ closedDisc → dist (p.1 z) p.2 < ε} := by
  have hf : Continuous fun p : (C(K, Sphere) × Sphere) × K => p.1.1 p.2 :=
    continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)
  have h := isClosed_exists_compact (P := fun (p : C(K, Sphere) × Sphere) z =>
    p.1 z ∈ closedDisc ∧ ε ≤ dist (p.1 z) p.2)
    ((closedDisc_closed.preimage hf).inter
      (isClosed_le continuous_const (hf.dist continuous_fst.snd)))
  convert h.isOpen_compl using 1
  ext p
  simp

theorem isOpen_small_test (ε : ℝ) :
    IsOpen {f : C(K, Sphere) | ∀ z w, f z ∈ closedDisc → f w ∈ closedDisc → dist (f z) (f w) < ε} := by
  have hf : Continuous fun p : C(K, Sphere) × (K × K) => p.1 p.2.1 :=
    continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst)
  have hg : Continuous fun p : C(K, Sphere) × (K × K) => p.1 p.2.2 :=
    continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd)
  have h := isClosed_exists_compact (P := fun (f : C(K, Sphere)) (p : K × K) =>
    (f p.1 ∈ closedDisc ∧ f p.2 ∈ closedDisc) ∧ ε ≤ dist (f p.1) (f p.2))
    (((closedDisc_closed.preimage hf).inter (closedDisc_closed.preimage hg)).inter
      (isClosed_le continuous_const (hf.dist hg)))
  convert h.isOpen_compl using 1
  ext f
  simp only [mem_ofPred_eq, mem_compl_iff, not_exists, Prod.forall, not_and, not_le, and_imp]

theorem isOpen_inside_test (ε : ℝ) :
    IsOpen {p : C(K, Sphere) × Closeds Sphere |
      ∀ z, p.1 z ∈ Metric.thickening ε (p.2 : Set Sphere)} := by
  have hf : Continuous fun p : (C(K, Sphere) × Closeds Sphere) × K => p.1.1 p.2 :=
    continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)
  have h := isClosed_exists_compact (P := fun (p : C(K, Sphere) × Closeds Sphere) z =>
    p.1 z ∉ Metric.thickening ε (p.2 : Set Sphere)) (((isOpen_mem_thickening_closeds ε).preimage
    (hf.prodMk continuous_fst.snd)).isClosed_compl)
  convert h.isOpen_compl using 1
  ext p
  simp

theorem isOpen_inside_side_test (ε : ℝ) :
    IsOpen {p : C(K, Sphere) × Closeds Sphere |
      ∀ z, p.1 z ∈ closedDisc → p.1 z ∈ Metric.thickening ε (p.2 : Set Sphere)} := by
  have hf : Continuous fun p : (C(K, Sphere) × Closeds Sphere) × K => p.1.1 p.2 :=
    continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)
  have h := isClosed_exists_compact (P := fun (p : C(K, Sphere) × Closeds Sphere) z =>
    p.1 z ∈ closedDisc ∧ p.1 z ∉ Metric.thickening ε (p.2 : Set Sphere)) ((closedDisc_closed.preimage hf).inter
    (((isOpen_mem_thickening_closeds ε).preimage (hf.prodMk continuous_fst.snd)).isClosed_compl))
  convert h.isOpen_compl using 1
  ext p
  simp

end Spatial

#print axioms isOpen_inside_side_test
end CriticalFK.P493
