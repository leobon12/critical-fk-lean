import CriticalFK.S07DefsConvergence
import CriticalFK.P112Basic
import CriticalFK.P103Run

/-! Interior and boundary facts for the physical closure charts. These use
only noncollapse and the actual chart selector; boundary injectivity is not
assumed. In particular, the selector's constant fallback is excluded. -/

noncomputable section
open Set Filter Topology Metric IGBlueprint
namespace CriticalFK.P149
open S07 S05

theorem noncollapsed_cht {f : ℂ → ℂ} (h : Noncollapsed f) :
    P112.Cht (f '' IGBlueprint.D) f := by
  refine ⟨h.1, h.2.1, h.2.2.bijOn_image, ?_⟩
  have hc : closure IGBlueprint.D = closedBall (0 : ℂ) 1 := P112.closureD
  rw [← hc]
  exact image_closure_of_isCompact
    (hc.symm ▸ isCompact_closedBall (0 : ℂ) 1) (hc.symm ▸ h.1)

theorem noncollapsed_boundary_off {f : ℂ → ℂ} (h : Noncollapsed f)
    {z : ℂ} (hz : ‖z‖ = 1) : f z ∉ f '' IGBlueprint.D :=
  (noncollapsed_cht h).off hz

/-- Boundary uniqueness also excludes every nontrivial connected part of a
closed-disk fiber. This is the zero-dimensional boundary input, before it is
transported to the source quotient. -/
theorem noncollapsed_fiber_totallyDisconnected {f : ℂ → ℂ} (h : Noncollapsed f)
    (p : ℂ) : IsTotallyDisconnected (closedBall (0 : ℂ) 1 ∩ f ⁻¹' {p}) := by
  have hC := noncollapsed_cht h
  have hconn : IsConnected (f '' IGBlueprint.D) :=
    (isConnected_ball (x := (0 : ℂ)) one_pos).image f
      (h.1.mono ball_subset_closedBall)
  intro C hsub hconnC
  exact P103.fiber_subsingleton hC.uo hconn ⟨h.2.1, hC.bij⟩ h.1 p hsub hconnC

/-- A fiber through an interior point is singleton in the WHOLE closed disk,
not merely in its interior. -/
theorem noncollapsed_closed_fiber {f : ℂ → ℂ} (h : Noncollapsed f)
    {z : ℂ} (hz : z ∈ IGBlueprint.D) :
    closedBall (0 : ℂ) 1 ∩ f ⁻¹' {f z} = {z} := by
  ext w
  constructor
  · rintro ⟨hw, he⟩
    change f w = f z at he
    have hwlt : ‖w‖ < 1 := by
      have hwle : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
      by_contra hn
      have hwe : ‖w‖ = 1 := le_antisymm hwle (not_lt.mp hn)
      exact noncollapsed_boundary_off h hwe ⟨z, hz, he.symm⟩
    exact h.2.2 (mem_ball_zero_iff.mpr hwlt) hz he
  · rintro rfl
    exact ⟨ball_subset_closedBall hz, rfl⟩

/-- On every noncollapsed canonical chart, `componentChart` has selected a
genuine component uniformization. No regularity of the boundary is needed. -/
theorem componentChart_genuine {U : Set ℂ}
    (h : Noncollapsed (componentChart U)) :
    IsComponentChart U (componentChart U) := by
  unfold componentChart at h ⊢
  unfold Noncollapsed at h
  split_ifs at h ⊢ with hex
  · exact ⟨hex.choose_spec.1.1.congr (P112.radial_ball _),
      hex.choose_spec.1.2.congr (P112.radial_ball _).symm⟩
  · have he := h.2.2 (x₁ := 0) (x₂ := (1 / 2 : ℂ))
      (by norm_num [IGBlueprint.D]) (by norm_num [IGBlueprint.D]) rfl
    norm_num at he

theorem componentChart_cht {U : Set ℂ}
    (h : Noncollapsed (componentChart U)) : P112.Cht U (componentChart U) := by
  have hc := noncollapsed_cht h
  rwa [(componentChart_genuine h).2.image_eq] at hc

theorem remaining_genuine {γ : ℝ} {p : CutSample} {t : NNReal}
    {c : Component S05.D}
    (hc : (cutReadout γ p).exploration.remaining t = some c)
    (h : Noncollapsed c.chart) :
    P112.Cht (targetComponent p.1 p.2 (completeAt γ p.1 p.2 t)) c.chart := by
  have he := (P103.remaining_spec hc).2
  rw [he] at h ⊢
  exact componentChart_cht h

theorem offspring_genuine {γ : ℝ} {p : CutSample} {n : ℕ}
    {c : PinchDisk S05.D}
    (hc : (cutReadout γ p).exploration.offspring n = some c)
    (h : Noncollapsed c.chart) :
    ∃ s U, IsComp (complementAt p.1 p.2 s) U ∧ P112.Cht U c.chart := by
  obtain ⟨s, U, hU, he⟩ := P103.offspring_spec hc
  refine ⟨s, U, hU, ?_⟩
  rw [he] at h ⊢
  exact componentChart_cht h

/-- All physical child interiors lie in the parent open disk, and all their
closure images lie in the parent closed disk. This follows from noncollapse
and the canonical component definition, including at charge two. -/
theorem offspring_inside_parent {γ : ℝ} {p : CutSample} {n : ℕ}
    {c : PinchDisk S05.D}
    (hc : (cutReadout γ p).exploration.offspring n = some c)
    (h : Noncollapsed c.chart) :
    c.chart '' IGBlueprint.D ⊆ IGBlueprint.D ∧
      c.chart '' closedBall (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1 := by
  obtain ⟨s, U, hU, hC⟩ := offspring_genuine hc h
  have hsub : U ⊆ IGBlueprint.D := (P112.comp_sub hU).trans sdiff_subset
  constructor
  · exact hC.bij.image_eq ▸ hsub
  · rw [hC.img, ← P112.closureD]
    exact closure_mono hsub

/-- In particular an interior physical child value cannot lie on the parent
circle. This is weaker than the later positive-circle disjointness claim. -/
theorem offspring_interior_misses_outer {γ : ℝ} {p : CutSample} {n : ℕ}
    {c : PinchDisk S05.D}
    (hc : (cutReadout γ p).exploration.offspring n = some c)
    (h : Noncollapsed c.chart) :
    Disjoint (c.chart '' IGBlueprint.D) (sphere (0 : ℂ) 1) := by
  apply disjoint_left.mpr
  intro z hz ho
  exact (mem_ball_zero_iff.mp ((offspring_inside_parent hc h).1 hz)).ne
    (mem_sphere_zero_iff_norm.mp ho)

end CriticalFK.P149
