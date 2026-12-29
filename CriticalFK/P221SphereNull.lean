import CriticalFK.P221SpherePassages
import CriticalFK.P221InternalComponents
import IGBlueprint.Lib.CurveBorel
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Spherical null families suffice for the finite-passage argument, including
unbounded planar components. Paper p. 101, second proof paragraph. -/
noncomputable section
open Set Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221

private theorem point_distance_le_sDiam {A : Set Sph} {x y : Sph}
    (hx : x ∈ A) (hy : y ∈ A) : sdist x y ≤ sDiam A := by
  have hb : BddAbove {d | ∃ u ∈ A, ∃ v ∈ A, d = sdist u v} := by
    refine ⟨Real.pi, ?_⟩
    rintro _ ⟨u, _, v, _, rfl⟩
    exact IGBlueprint.Lib.CurveBorel.sdist_le_pi u v
  exact le_csSup hb ⟨x, hx, y, hy, rfl⟩

/-- A fixed compact observation and open buffer force a positive spherical
diameter on every set meeting the observation and escaping the buffer. -/
theorem spherical_buffer_diameter (K O : Set Sph) (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ δ > 0, ∀ A : Set Sph, (A ∩ K).Nonempty → ¬ A ⊆ O → δ ≤ sDiam A := by
  let := IGBlueprint.Lib.CurveBorel.sphMetric
  obtain ⟨δ, hδ, hballs⟩ := lebesgue_number_lemma_of_metric (c := fun _ : Unit => O)
    hK (fun _ => hO) (fun x hx => mem_iUnion.mpr ⟨(), hKO hx⟩)
  refine ⟨δ, hδ, ?_⟩
  rintro A ⟨x, hxA, hxK⟩ hAO
  obtain ⟨y, hyA, hyO⟩ := Set.not_subset.mp hAO
  obtain ⟨_, hball⟩ := hballs x hxK
  have hd : δ ≤ dist y x := le_of_not_gt (fun h => hyO (hball h))
  exact hd.trans ((IGBlueprint.Lib.CurveBorel.dist_le_sdist y x).trans
    (point_distance_le_sDiam hyA hxA))

theorem finite_external_passages_of_spherical_null_family (D : Set ℂ)
    (z : ℂ) (r R : ℝ) (hrR : r < R)
    (hnull : ∀ ε > 0, (connectedComponentIn D ''
      {x ∈ D | ε ≤ sDiam (closure (pt '' connectedComponentIn D x))}).Finite)
    (hchart : ∀ x ∈ D, ∃ G : Set Sph,
      JordanDisk G ∧ pt ⁻¹' G = connectedComponentIn D x) :
    let A := D ∩ ball z R
    (connectedComponentIn A ''
      {x ∈ A ∩ closedBall z r |
        ¬ closure (connectedComponentIn A x) ⊆ ball z R}).Finite := by
  apply finite_external_passages_of_spherical_charts D z r R hrR _ hchart
  obtain ⟨δ, hδ, hlower⟩ := spherical_buffer_diameter
    (pt '' closedBall z r) (pt '' ball z R)
    ((isCompact_closedBall z r).image OnePoint.continuous_coe)
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
    (image_mono (closedBall_subset_ball hrR))
  apply (hnull δ hδ).subset
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, ⟨hx.1.1, hlower _ ?_ ?_⟩, rfl⟩
  · exact ⟨pt x, subset_closure (mem_image_of_mem pt (mem_connectedComponentIn hx.1.1)),
      mem_image_of_mem pt hx.1.2⟩
  · intro hsub
    apply hx.2
    intro y hy
    have hym := image_closure_subset_closure_image OnePoint.continuous_coe
      (mem_image_of_mem pt hy)
    obtain ⟨v, hv, he⟩ := hsub hym
    exact OnePoint.coe_injective he ▸ hv

/-- Exact two-stage grouping, permitting the exterior side of a spherical
Jordan disk. Only the joint local complements must have finite range. -/
theorem finite_caller_groupings_of_spherical_null_family {T : Type*}
    (C : T → S11.UnroutedCaller) (z : ℂ) (r R : ℝ) (hrR : r < R)
    (hlocal : (range (fun t k =>
      (points (C t).node.domain \ S11.stageTrace (C t) k) ∩ ball z R)).Finite)
    (hchart : ∀ t k x, x ∈ points (C t).node.domain \ S11.stageTrace (C t) k →
      ∃ G : Set Sph, JordanDisk G ∧ pt ⁻¹' G = connectedComponentIn
        (points (C t).node.domain \ S11.stageTrace (C t) k) x)
    (hnull : ∀ t k ε, 0 < ε →
      let D := points (C t).node.domain \ S11.stageTrace (C t) k
      (connectedComponentIn D ''
        {x ∈ D | ε ≤ sDiam (closure (pt '' connectedComponentIn D x))}).Finite) :
    (range (fun t => S11.componentGrouping (C t) (win (ball z r)))).Finite := by
  have hVr : points (win (ball z r)) = ball z r := isOpen_ball.interior_eq
  have hBR : points (win (ball z R)) = ball z R := isOpen_ball.interior_eq
  apply finite_groupings_of_finite_local_complements C (win (ball z r)) (win (ball z R))
  · rw [hVr, hBR]
    exact ball_subset_ball hrR.le
  · simpa only [hBR] using hlocal
  · intro t k
    rw [hBR, hVr]
    have hf := finite_external_passages_of_spherical_null_family
      (points (C t).node.domain \ S11.stageTrace (C t) k)
      z r R hrR (hnull t k) (hchart t k)
    apply hf.subset (image_mono ?_)
    intro x hx
    exact ⟨⟨hx.1.1, ball_subset_closedBall hx.1.2⟩, hx.2⟩

end CriticalFK.P221
