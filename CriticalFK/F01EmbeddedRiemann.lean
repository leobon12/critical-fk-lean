import CriticalFK.F01Invariance
import IGBlueprint.Lib.N30_1DiskEmbedding
import InteractingSLE.Foundations.Topology.SimplyConnected

/-! Carathéodory maps for the images of actual embedded closed disks. -/

noncomputable section
open Set Metric Topology

namespace CriticalFK.F01

theorem exists_disk_map_for_embedding {v : ℂ → ℂ}
    (hvc : ContinuousOn v (closedBall 0 1)) (hvi : InjOn v (closedBall 0 1))
    {p : ℂ} (hp : p ∈ v '' ball (0 : ℂ) 1) :
    ∃ φ : ℂ → ℂ, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
      DifferentiableOn ℂ φ (ball 0 1) ∧ φ 0 = p ∧
      φ '' ball (0 : ℂ) 1 = v '' ball (0 : ℂ) 1 ∧
      φ '' closedBall (0 : ℂ) 1 = v '' closedBall (0 : ℂ) 1 := by
  have hvo : IsOpen (v '' ball 0 1) := IGBlueprint.Lib.N11_4Tfr.isOpen_image isOpen_ball
    (hvc.mono ball_subset_closedBall) (hvi.mono ball_subset_closedBall)
  obtain ⟨E, hE⟩ := IGBlueprint.Lib.N30_1DiskEmbedding.exists_homeo_extending_disk hvc hvi hvo
  have hEB : E '' ball (0 : ℂ) 1 = v '' ball 0 1 :=
    image_congr (hE.mono ball_subset_closedBall)
  have hEK : E '' closedBall (0 : ℂ) 1 = v '' closedBall 0 1 := image_congr hE
  have hconn : IsConnected (v '' ball (0 : ℂ) 1) :=
    (Metric.isConnected_ball one_pos).image v (hvc.mono ball_subset_closedBall)
  have hsc : IsSimplyConnected (v '' ball (0 : ℂ) 1) := by
    rw [← hEB, E.isSimplyConnected_image]
    exact InteractingSLE.isSimplyConnected_ball 0 one_pos
  have hbounded : Bornology.IsBounded (v '' ball (0 : ℂ) 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn hvc).isBounded.subset (image_mono ball_subset_closedBall)
  have hfront : frontier (v '' ball (0 : ℂ) 1) = E '' sphere (0 : ℂ) 1 := by
    rw [← hEB, ← E.image_frontier, frontier_ball _ one_ne_zero]
  have hJ : LQGMetric.JordanMap.IsJordanCurve (frontier (v '' ball (0 : ℂ) 1)) :=
    ⟨E, E.continuous.continuousOn, E.injective.injOn, hfront.symm⟩
  obtain ⟨φ, hφc, hφi, hφd, hφ0, hφB, hφS⟩ :=
    InteractingSLE.Foundations.Schoenflies.carath_basepoint hvo hconn.isPreconnected hp hbounded
      (fun _ ha => InteractingSLE.not_isBounded_connectedComponentIn_compl_of_isSimplyConnected hvo hsc ha) hJ
  refine ⟨φ, hφc, hφi, hφd, hφ0, hφB, ?_⟩
  rw [← ball_union_sphere, image_union, hφB, hφS, ← closure_eq_self_union_frontier,
    ← hEB, ← E.image_closure, closure_ball _ one_ne_zero]
  simpa only [ball_union_sphere] using hEK

end CriticalFK.F01
