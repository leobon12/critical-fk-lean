import CriticalFK.S10DefsEnergy
import CriticalFK.S10DefsGraph
import CriticalFK.S10DefsRegularity

/-! Small witnesses and edge cases for S10's raw definitions. These do not
claim any of the local-set, Palm, or geometric probability obligations. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal
namespace CriticalFK.S10

theorem points_dWin : points dWin = D := isOpen_ball.interior_eq

theorem onSphere_dWin : onSphere dWin = disc := by
  simp only [onSphere, points_dWin, disc]

theorem round_extended_identity : Extended id disc disc := by
  have hD : IsRegion disc :=
    ⟨OnePoint.isOpenMap_coe _ isOpen_ball,
      (isConnected_ball one_pos).image _ OnePoint.continuous_coe.continuousOn⟩
  refine ⟨⟨hD, hD, bijOn_id _, continuousOn_id, fun z _ _ => ?_⟩, continuousOn_id⟩
  exact differentiableAt_id

theorem round_isJordanWindow : IsJordanWindow dWin := by
  refine ⟨?_, ?_⟩
  · rw [onSphere_dWin]
    exact ⟨id, round_extended_identity, injOn_id _⟩
  · rw [points_dWin]
    exact Metric.isBounded_ball

theorem round_isDirichletDomain : IsDirichletDomain dWin := by
  exact Or.inl ⟨⟨id, onSphere_dWin ▸ round_extended_identity.1⟩, round_isJordanWindow.2⟩

theorem identity_isJordanConformalMap : JordanConformalMap id dWin := by
  refine ⟨round_isJordanWindow, differentiableOn_id, ?_, ?_, continuousOn_id, injOn_id _⟩
  · intro z hz
    simp
  · rw [points_dWin]
    exact bijOn_id D

example (G : WallGraph) : graphDistance G G.base.loop = 0 := by
  apply le_antisymm
  · exact sInf_le ⟨0, rfl, WallWalk.nil _ (Or.inl rfl)⟩
  · exact bot_le

example (G : WallGraph) (L : ST3.Loop)
    (h : ∀ n, ¬ WallWalk G G.base.loop L n) : graphDistance G L = ⊤ := by
  have he : {d : ℕ∞ | ∃ n : ℕ, d = n ∧ WallWalk G G.base.loop L n} = ∅ := by
    ext d
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    rintro ⟨n, hn, hw⟩
    exact h n hw
  simp [graphDistance, he]

example (G : WallGraph) (j : ℕ) (z : Sph) (hz : z ∈ graphBall G j) :
    FiniteWallArcs G j (Curve.const z) := FiniteWallArcs.point z hz

example : orderedMarkMass (0 : Measure ℝ) = 0 := by
  simp [orderedMarkMass]

end CriticalFK.S10
