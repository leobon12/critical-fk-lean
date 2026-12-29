import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology

namespace CriticalFK.F03

/-- Differentiation of a compact real interval integral on an open parameter domain. -/
theorem hasDerivAt_intervalIntegral_on_open {𝕜 : Type*} [RCLike 𝕜]
    {F D : 𝕜 → ℝ → 𝕜} {U : Set 𝕜} {z : 𝕜} {a b : ℝ}
    (hU : IsOpen U) (hz : z ∈ U) (hab : a ≤ b)
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b))
    (hD : ContinuousOn (Function.uncurry D) (U ×ˢ Icc a b))
    (hder : ∀ w ∈ U, ∀ θ ∈ Icc a b, HasDerivAt (fun w => F w θ) (D w θ) w) :
    HasDerivAt (fun w => ∫ θ in a..b, F w θ) (∫ θ in a..b, D z θ) z := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU z hz
  have hr2 : 0 < r / 2 := by linarith
  have hclosed : closedBall z (r / 2) ⊆ U := by
    intro w hw
    apply hsub
    rw [mem_closedBall] at hw
    rw [mem_ball]
    linarith
  have hball : ball z (r / 2) ⊆ U := ball_subset_closedBall.trans hclosed
  have hcomp := (isCompact_closedBall z (r / 2)).prod (isCompact_Icc (a := a) (b := b))
  obtain ⟨C, hC⟩ := hcomp.bddAbove_image
    (hD.mono (Set.prod_mono hclosed Subset.rfl)).norm
  have hfc (w : 𝕜) (hw : w ∈ U) : ContinuousOn (F w) (Icc a b) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ => ⟨hw, hθ⟩)
  have hdc : ContinuousOn (D z) (Icc a b) :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ => ⟨hz, hθ⟩)
  have hI : uIoc a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := D) (s := ball z (r / 2)) (bound := fun _ => C)
    (ball_mem_nhds z hr2) _ _ _ _ intervalIntegrable_const _).2
  · filter_upwards [hU.mem_nhds hz] with w hw
    exact ((hfc w hw).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact (hfc z hz).intervalIntegrable_of_Icc hab
  · exact (hdc.mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall (fun θ hθ w hw => hC
      (mem_image_of_mem (fun q : 𝕜 × ℝ => ‖D q.1 q.2‖)
        (show (w, θ) ∈ closedBall z (r / 2) ×ˢ Icc a b from
          ⟨ball_subset_closedBall hw, hI hθ⟩)))
  · exact Eventually.of_forall (fun θ hθ w hw => hder w (hball hw) θ (hI hθ))

end CriticalFK.F03
