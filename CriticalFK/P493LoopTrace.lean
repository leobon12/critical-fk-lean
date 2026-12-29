import CriticalFK.P493CompactTests
import CriticalFK.P493Matching

/-! Loop traces as compact sets, with Borel tests against the unresolved hole. -/
noncomputable section
open Set MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P493
open ST3

def loopTrace (η : Loop) : Closeds Sphere := compactRange (Quot.out η)

theorem loopTrace_lipschitz : LipschitzWith 1 loopTrace := by
  intro a b
  have hr : Metric.hausdorffDist a.trace b.trace ≤ dist a b := by
    apply le_of_forall_gt
    intro r hr
    obtain ⟨e, he⟩ := P12.frechet_exists_lt hr
    apply lt_of_le_of_lt ?_ he
    apply Metric.hausdorffDist_le_of_mem_dist dist_nonneg
    · rintro _ ⟨z, rfl⟩
      exact ⟨(Quot.out b : ParametrizedLoop) (e z), ⟨e z, rfl⟩,
        ContinuousMap.dist_apply_le_dist (f := (Quot.out a : ParametrizedLoop))
          (g := P12.reparam (Quot.out b) e) z⟩
    · rintro _ ⟨z, rfl⟩
      refine ⟨(Quot.out a : ParametrizedLoop) (e.symm z), ⟨e.symm z, rfl⟩, ?_⟩
      have h := ContinuousMap.dist_apply_le_dist (f := (Quot.out a : ParametrizedLoop))
        (g := P12.reparam (Quot.out b) e) (e.symm z)
      simpa only [P12.reparam, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        e.apply_symm_apply, dist_comm] using h
  have hf : Metric.hausdorffEDist a.trace b.trace ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (range_nonempty _) (range_nonempty _)
      (isCompact_range (Quot.out a : ParametrizedLoop).continuous).isBounded
      (isCompact_range (Quot.out b : ParametrizedLoop).continuous).isBounded
  change Metric.hausdorffEDist a.trace b.trace ≤ (1 : ℝ≥0∞) * edist a b
  rw [one_mul, edist_dist, ← ENNReal.ofReal_toReal hf]
  exact ENNReal.ofReal_le_ofReal hr

theorem continuous_loopTrace : Continuous loopTrace := loopTrace_lipschitz.continuous

theorem isOpen_closeds_inside (ε : ℝ) :
    IsOpen {p : Closeds Sphere × Closeds Sphere | (p.1 : Set Sphere) ⊆ Metric.thickening ε p.2} := by
  have h : IsClosed {p : (Closeds Sphere × Closeds Sphere) × Sphere |
      p.2 ∈ p.1.1 ∧ p.2 ∉ Metric.thickening ε (p.1.2 : Set Sphere)} :=
    (isClosed_mem_closeds.preimage (continuous_snd.prodMk continuous_fst.fst)).inter
      ((isOpen_mem_thickening_closeds ε).preimage
        (continuous_snd.prodMk continuous_fst.snd)).isClosed_compl
  have hc := isClosed_exists_compact (P := fun (p : Closeds Sphere × Closeds Sphere) z =>
    z ∈ p.1 ∧ z ∉ Metric.thickening ε (p.2 : Set Sphere)) h
  convert hc.isOpen_compl using 1
  ext p
  simp [Set.subset_def]

theorem insideOne_singleton_iff (ε : ℝ) (R : Set ℂ) (S : Set Sphere) :
    S48.InsideOne ε {R} S ↔ S ⊆ Metric.thickening ε (OnePoint.some '' R) := by
  simp only [S48.InsideOne, mem_singleton_iff, exists_eq_left]
  constructor
  · intro h z hz
    obtain ⟨u, hu, hd⟩ := h z hz
    exact Metric.mem_thickening_iff.2 ⟨OnePoint.some u, ⟨u, hu, rfl⟩, hd⟩
  · intro h z hz
    obtain ⟨_, ⟨u, hu, rfl⟩, hd⟩ := Metric.mem_thickening_iff.1 (h hz)
    exact ⟨u, hu, hd⟩

#print axioms continuous_loopTrace
end CriticalFK.P493
