import CriticalFK.P414Vanish
import CriticalFK.P418Vertex
import CriticalFK.P418Target
import CriticalFK.S22StatementsGraphs

/-! P418: E11.23, p.212, from U11.7c alone. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace CriticalFK.P418

theorem E11_23_of (h : CriticalFK.S22.U11_7c) : CriticalFK.S22.E11_23 := by
  intro ξ D hD
  refine ⟨fun n => P414.calibrationRoot_pos _ _, ?_⟩
  set t := S22.calibrationResponse (S22.targetDistanceLaw D) 1
  have ht : 0 < t := target_response_pos hD
  have ht1 : t < 1 := by have := target_probability hD; exact response_lt_one _ _
  have hs : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - t) := ENNReal.ofReal_pos.mpr (sub_pos.mpr ht1)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((tendsto_order.mp h).2 _ hs)
  refine ⟨n₀, fun n hn => ?_⟩
  have := sampledDistanceLaw_probability ⟨n + 1, Nat.succ_pos n⟩
  have hnn := sampledDistance_nonneg ⟨n + 1, Nat.succ_pos n⟩
  set μ := S22.sampledDistanceLaw ⟨n + 1, Nat.succ_pos n⟩
  have hp : ENNReal.ofReal t < μ (Ioi 0) := by
    by_contra hle
    have h1 : (1 : ℝ≥0∞) ≤ μ {0} + μ (Ioi 0) := by
      rw [← measure_univ (μ := μ)]
      refine le_trans (measure_mono_ae (hnn.mono fun y hy _ => ?_)) (measure_union_le _ _)
      rcases hy.eq_or_lt with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr hy
    have h2 : μ {0} + μ (Ioi 0) < ENNReal.ofReal (1 - t) + ENNReal.ofReal t :=
      ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) (hn₀ n hn) (not_lt.mp hle)
    rw [← ENNReal.ofReal_add (sub_pos.mpr ht1).le ht.le, sub_add_cancel, ENNReal.ofReal_one] at h2
    exact absurd (h1.trans_lt h2) (lt_irrefl _)
  have hr := root_exists_unique μ hnn ht hp
  exact ⟨hr, (root_spec hr).2⟩

#print axioms E11_23_of
end CriticalFK.P418
