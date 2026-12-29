import CriticalFK.S32Defs

/-! Geometry and non-vacuity checks for the line specialization. These helpers
allow the original S31 field propositions to be applied without restating them. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S32

theorem admissible_real_image {z r t₀ : ℝ} {K : Set ℝ}
    (h : Admissible z r K t₀) :
    S31.Admissible (z : ℂ) r ((fun x : ℝ => (x : ℂ)) '' K) t₀ := by
  rcases h with ⟨hr, hK, _, ht, hm⟩
  refine ⟨hr, hK.image Complex.continuous_ofReal, ?_, ht, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hm x hx (Metric.mem_closedBall_self (by positivity))
  · rintro _ ⟨x, hx, rfl⟩
    exact hm x hx

theorem admissible_empty {z r t₀ : ℝ} (hr : 0 < r) (ht : 1 ≤ t₀) :
    Admissible z r ∅ t₀ := by
  exact ⟨hr, isCompact_empty, empty_subset _, ht, by simp⟩

/-- A nonempty compact satisfies the actual interior-circle margin. -/
theorem admissible_witness : Admissible 0 4 {0} 1 := by
  refine ⟨by norm_num, isCompact_singleton, ?_, le_rfl, ?_⟩
  · norm_num [edgeInterval, singleton_subset_iff]
  · intro x hx
    have hx : x = 0 := mem_singleton_iff.mp hx
    subst x
    intro w hw
    apply Metric.mem_ball.mpr
    have he : Real.exp (-(1 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hd : dist w (0 : ℂ) ≤ 2 * Real.exp (-(1 : ℝ)) := by
      simpa using Metric.mem_closedBall.mp hw
    norm_num only [Complex.ofReal_zero]
    linarith

theorem nonnegTest_zero (K : Set ℝ) : NonnegTest K (0 : C(ℝ, ℝ)) := by
  constructor
  · simp
  · intro x
    simp

end CriticalFK.S32
