import CriticalFK.P1856Defs
import CriticalFK.P1311Estimate
import CriticalFK.P1909
import CriticalFK.P1469

/-! P2127: the start flags of the actual scenes have bit false, almost surely at all sizes (no named step is used). -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CriticalFK.P2127
open I01 P1856

theorem sample_bit (C : Case) : ∀ᵐ ω ∂C.x.primary.law, ∀ j, (C.x.primary.finite j ω).2.2.2 = false := by
  refine ae_all_iff.2 fun j => ?_
  rcases (P1469.extraction_of (P599.marked_of_surface C.kind C.x C.blocks.1)).1 with h | ⟨n, h⟩
  · obtain ⟨-, hj, hl⟩ := h.2.1 j
    have h1 := P1311.start_bit (C.x.primary.scale j)
    rw [← hl] at h1
    exact ae_of_ae_map hj.aemeasurable h1
  · have h1 := P1909.start_bit (n j) (C.x.primary.scale j)
    rw [← (h.2.2.1 j).2] at h1
    exact ae_of_ae_map (h.2.2.1 j).1.aemeasurable h1

theorem case_bit (C : Case) : ∀ᵐ s ∂C.law, ∀ j, (C.scene j s).real.sample.2.2.2 = false := by
  have : SFinite mosaicMarkLaw := by
    have : IsProbabilityMeasure seedsLaw := P657.seeds_probability
    unfold mosaicMarkLaw; infer_instance
  exact Measure.quasiMeasurePreserving_fst.ae (sample_bit C)

/-- The same on the charts of one code with bounded marks. -/
theorem stage_bit (C : Case) (A : Set (C.Ω × MosaicMarks)) : ∀ᵐ s ∂C.law.restrict A, ∀ j, (C.scene j s).real.sample.2.2.2 = false :=
  ae_restrict_of_ae (case_bit C)

end CriticalFK.P2127
#print axioms CriticalFK.P2127.stage_bit
