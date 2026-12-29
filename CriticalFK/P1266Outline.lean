import CriticalFK.P511Plan

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1266

/-- The finite averaging estimate is the only input still needed here. -/
def FiniteShiftEstimate : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (n : ℕ)
    (f : BoundedContinuousFunction (I01.MainTangentArray c.moment) ℝ),
    ‖(∫ w, f (fun h => w (h + 1)) ∂I01.mainShiftLaw c buffers s interval n) -
      ∫ w, f w ∂I01.mainShiftLaw c buffers s interval n‖ ≤
        (2 * ‖f‖) * ((S20.logLevels c (s n)).card : ℝ)⁻¹

theorem Gap6_from_estimate (he : FiniteShiftEstimate) : P511.Gap6 := by
  intro c buffers s interval φ μ hs _ hx
  haveI := hx.2.1
  have hT : Continuous (fun w : I01.MainTangentArray c.moment => fun h => w (h + 1)) :=
    continuous_pi fun h => continuous_apply (h + 1)
  have hm := P511.weak_map hx.2.2 hT
  apply P511.weak_unique hm
  refine ⟨hm.1, inferInstance, fun f => ?_⟩
  have herr : Tendsto (fun n =>
      (∫ w, f (fun h => w (h + 1)) ∂I01.mainShiftLaw c buffers s interval (φ n)) -
      ∫ w, f w ∂I01.mainShiftLaw c buffers s interval (φ n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => he c buffers s interval (φ n) f)
    simpa using (P511.logLevels_card_inv_tendsto hs).comp hx.1.tendsto_atTop
      |>.const_mul (2 * ‖f‖)
  have ht := herr.add (hx.2.2.2.2 f)
  simpa only [sub_add_cancel, zero_add,
    integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable] using ht

end CriticalFK.P1266
