import CriticalFK.P208Proper
import CriticalFK.S10DefsDouble
import IGBlueprint.Lib.N31_5FinCoD

noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

abbrev BallCode := (ℚ × ℚ) × {r : ℚ // 0 < r}

def codedBall (q : BallCode) : Window :=
  ⟨ball (Lib.N31_5Fin.rp q.1) (q.2.val : ℝ), isOpen_ball⟩

theorem codedBall_coordinate (q : BallCode) : CoordinateBall (codedBall q) :=
  ⟨_, _, by exact_mod_cast q.2.property, rfl⟩

/-- Countably many coordinate balls cover every finite point, with their
spherical closures contained in any prescribed open neighborhood. -/
theorem codedBall_basis {U : Region} (hU : IsOpen U) {z : ℂ} (hz : pt z ∈ U) :
    ∃ q : BallCode, pt z ∈ onSphere (codedBall q) ∧
      closure (onSphere (codedBall q)) ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (hU.preimage OnePoint.continuous_coe) z hz
  obtain ⟨c, r, hzr, hclosed⟩ := Lib.N31_5Fin.Com.exists_disc z hε
  have hr : 0 < r := by exact_mod_cast pos_of_mem_ball hzr
  refine ⟨(c, ⟨r, hr⟩), ⟨z, hzr, rfl⟩, ?_⟩
  have hcomp : IsCompact (pt '' closedBall (Lib.N31_5Fin.rp c) (r : ℝ)) :=
    (isCompact_closedBall _ _).image OnePoint.continuous_coe
  have hsub : closure (onSphere (codedBall (c, ⟨r, hr⟩))) ⊆
      pt '' closedBall (Lib.N31_5Fin.rp c) (r : ℝ) :=
    closure_minimal (image_mono ball_subset_closedBall) hcomp.isClosed
  rintro x hx
  obtain ⟨w, hw, rfl⟩ := hsub hx
  exact hball (hclosed hw)

/-- A nonempty relatively open part of a simple loop has a finite point;
it cannot consist solely of the pole. -/
theorem exists_finite_wall_point {W : Wall} (hW : W.Valid) {U : Region}
    (hU : IsOpen U) (hne : (W.loop.trace ∩ U).Nonempty) :
    ∃ z : ℂ, pt z ∈ W.loop.trace ∩ U := by
  obtain ⟨x, hxW, hxU⟩ := hne
  rw [← wallParam_turn hW 0] at hxW
  obtain ⟨θ, -, rfl⟩ := hxW
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (hU.preimage (wallParam_cont hW)) θ hxU
  let δ := min (ε / 2) Real.pi
  have hδ : 0 < δ := lt_min (half_pos hε) Real.pi_pos
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδπ : δ < 2 * Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hyU : wallParam W (θ + δ) ∈ U := hball (by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδε)
  have hne : wallParam W θ ≠ wallParam W (θ + δ) := by
    intro he
    have he' := wallParam_inj hW (show θ + δ < θ + 2 * Real.pi by linarith)
      (show θ ∈ Icc θ (θ + δ) from ⟨le_rfl, by linarith⟩)
      (show θ + δ ∈ Icc θ (θ + δ) from ⟨by linarith, le_rfl⟩) he
    linarith
  by_cases hθ : wallParam W θ = pole
  · have hy : wallParam W (θ + δ) ≠ pole := fun he => hne (hθ.trans he.symm)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hy
    refine ⟨z, ?_⟩
    change pt z = wallParam W (θ + δ) at hz
    rw [hz]; exact ⟨wallParam_mem hW _, hyU⟩
  · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hθ
    refine ⟨z, ?_⟩
    change pt z = wallParam W θ at hz
    rw [hz]; exact ⟨wallParam_mem hW _, hxU⟩

/-- An entry into one side is witnessed by a proper arc in a member of a
fixed countable family, whose entire closed trace stays on that side. -/
theorem properArc_on_side {W V : Wall} (hW : W.Valid) (hV : V.Valid) (s : Side)
    (hne : (V.loop.trace ∩ W.side s).Nonempty)
    (hmeet : (V.loop.trace ∩ W.loop.trace).Nonempty) :
    ∃ q : BallCode, ∃ a : Curve, ProperArc (codedBall q) V a ∧
      a.trace ⊆ W.side s := by
  obtain ⟨_, hs⟩ := P205.side_twoSides hW s
  obtain ⟨z, hzV, hzS⟩ := exists_finite_wall_point hV hs.openA hne
  obtain ⟨q, hzq, hq⟩ := codedBall_basis hs.openA hzS
  have hmiss : ¬ V.loop.trace ⊆ closure (onSphere (codedBall q)) := by
    intro h
    obtain ⟨w, hwV, hwW⟩ := hmeet
    exact hs.disjA.le_bot ⟨hq (h hwV), hwW⟩
  obtain ⟨a, ha, -⟩ := properArc_at hV (codedBall q)
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ (codedBall q).isOpen) ⟨hzV, hzq⟩ hmiss
  exact ⟨q, a, ha, (properArc_in_closure ha).trans hq⟩

end CriticalFK.P208
