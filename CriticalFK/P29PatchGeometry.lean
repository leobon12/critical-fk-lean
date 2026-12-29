import CriticalFK.P29CoordinateLines

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

theorem coordinateLine_ball_buffer (i : Fin 2) {c : ℂ} {r y x : ℝ}
    (hy : y ∈ Icc (transverse i c - 2 * r) (transverse i c + 2 * r))
    (hx : x ∈ Icc (coordinate i c - 2 * r) (coordinate i c + 2 * r)) :
    closedBall (coordinateLine i y x) r ⊆ closedBall c (5 * r) := by
  have hxd : dist x (coordinate i c) ≤ 2 * r := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hyd : dist y (transverse i c) ≤ 2 * r := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  intro z hz
  apply mem_closedBall.mpr
  have hh := dist_triangle z (coordinateLine i y x) c
  have hh' := coordinateLine_dist_le i y x c
  have hzz := mem_closedBall.mp hz
  linarith

theorem coordinate_slice_support {φ : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hs : Function.support φ ⊆ ball c r) (i : Fin 2) (y : ℝ) :
    Function.support (fun x => φ (coordinateLine i y x)) ⊆
      Ioo (coordinate i c - 2 * r) (coordinate i c + 2 * r) := by
  intro x hx
  have hdist := (coordinate_dist_le i (coordinateLine i y x) c).trans_lt (hs hx)
  rw [coordinate_coordinateLine, Real.dist_eq, abs_lt] at hdist
  constructor <;> linarith [hdist.1, hdist.2]

theorem coordinate_slice_zero {φ : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hs : Function.support φ ⊆ ball c r) (i : Fin 2) {y : ℝ}
    (hy : y ∉ Icc (transverse i c - 2 * r) (transverse i c + 2 * r)) (x : ℝ) :
    φ (coordinateLine i y x) = 0 := by
  by_contra h
  have hdist := (transverse_dist_le i (coordinateLine i y x) c).trans_lt (hs h)
  rw [transverse_coordinateLine, Real.dist_eq, abs_lt] at hdist
  apply hy
  constructor <;> linarith [hdist.1, hdist.2]

theorem closedBall_patch_buffer (f : OpenPartialHomeomorph ℂ ℂ) {c : ℂ} {r : ℝ}
    (hsource : closedBall c (6 * r) ⊆ f.source) :
    ∀ z ∈ closedBall c (5 * r), closedBall z r ⊆ f.source := by
  intro z hz w hw
  apply hsource
  apply mem_closedBall.mpr
  have ht := dist_triangle w z c
  have hz' := mem_closedBall.mp hz
  have hw' := mem_closedBall.mp hw
  linarith

end CriticalFK.P29
