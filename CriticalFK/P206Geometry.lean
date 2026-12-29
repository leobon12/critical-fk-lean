import CriticalFK.S10DefsRegularity
import IGBlueprint.Lib.N17_2Window

noncomputable section
open MeasureTheory Set Topology IGBlueprint

namespace CriticalFK.P206
open S10

/-- Thinness passes to subsets, with exactly the same local constants. -/
theorem smallCarpet_mono {U : Window} {A B : Set ℂ}
    (hB : SmallCarpet U B) (hAB : A ⊆ B) : SmallCarpet U A := by
  intro K hK hKU
  obtain ⟨C, d, hC, hd, N, hN⟩ := hB K hK hKU
  refine ⟨C, d, hC, hd, N, fun n hn => ?_⟩
  apply le_trans (measure_mono ?_) (hN n hn)
  rintro z ⟨w, ⟨hw, hK⟩, hz⟩
  exact ⟨w, ⟨hAB hw, hK⟩, hz⟩

/-- The closed arc includes only limits of its open part. This uses the
actual continuous representative, so it also checks the endpoint convention. -/
theorem trace_subset_closure_openTrace (a : Curve) :
    a.trace ⊆ closure a.openTrace := by
  have h := image_closure_subset_closure_image
    (s := Ioo (0 : ℝ) 1) (Lib.N17_2Window.continuous_run a)
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at h
  exact h

/-- The component clause, including its endpoints, puts a proper observed
arc inside its parent loop. No correctness of a selected chart is assumed. -/
theorem properArc_trace_subset {B : Window} {W : S10.Wall} {a : Curve}
    (h : ProperArc B W a) : a.trace ⊆ W.loop.trace := by
  obtain ⟨z, hz, he⟩ := h.2.2.2.1
  have hsub : a.openTrace ⊆ W.loop.trace := by
    rw [he]
    exact (connectedComponentIn_subset _ _).trans inter_subset_left
  have hclosed : IsClosed W.loop.trace :=
    (isCompact_range (Quot.out W.loop : ST3.ParametrizedLoop).continuous).isClosed
  exact (trace_subset_closure_openTrace a).trans (closure_minimal hsub hclosed)

theorem properArc_smallCarpet {B : Window} {W : S10.Wall} {a : Curve}
    (h : ProperArc B W a) (hW : SmallCarpet ⊤ (pt ⁻¹' W.loop.trace)) :
    SmallCarpet ⊤ a.finiteTrace :=
  smallCarpet_mono hW (preimage_mono (properArc_trace_subset h))

end CriticalFK.P206
