import CriticalFK.P10MobiusChart
import CriticalFK.P60BumpLimit

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CriticalFK.P60
open IGBlueprint IGBlueprint.Lib N76_1Fin N76_1CircleIndex

def turn (b : Bool) (u : ℂ) : ℂ := if b then star u else u

theorem turn_continuous (b : Bool) : Continuous (turn b) := by
  cases b
  · exact continuous_id
  · exact continuous_star

theorem turn_norm (b : Bool) (u : ℂ) : ‖turn b u‖ = ‖u‖ := by cases b <;> simp [turn]

theorem turn_dist (b : Bool) (u v : ℂ) : ‖turn b u - turn b v‖ = ‖u - v‖ := by
  cases b <;> simp [turn, ← map_sub]

structure AnalyticCircles (F : ℂ → ℂ) (z : ℂ) (r : ℝ) where
  orientation : Bool
  delta : ℝ
  radius : ℝ
  delta_pos : 0 < delta
  radius_gt : 1 < radius
  extend : ℂ → ℂ → ℂ
  continuous : ContinuousOn (Function.uncurry extend)
    (closedBall z delta ×ˢ closedBall 0 radius)
  analytic : ∀ v ∈ closedBall z delta, DifferentiableOn ℂ (extend v) (closedBall 0 radius)
  agrees : ∀ v ∈ closedBall z delta, ∀ u : UnitCircle,
    extend v u.val = F (v + r • turn orientation u.val)

theorem affine_den_ne {A B w : ℂ} {R : ℝ}
    (h : ‖A‖ * R < ‖B‖) (hw : ‖w‖ ≤ R) : A * w + B ≠ 0 := by
  intro he
  have hnorm : ‖B‖ = ‖A * w‖ := by rw [eq_neg_of_add_eq_zero_right he, norm_neg]
  have hle := mul_le_mul_of_nonneg_left hw (norm_nonneg A)
  rw [← norm_mul, ← hnorm] at hle
  exact (not_lt_of_ge hle) h

theorem centre_room {f : ℂ → ℝ} (hf : Continuous f) {z : ℂ} {c : ℝ} (h : f z < c) :
    ∃ δ > 0, ∀ v ∈ closedBall z δ, f v < c := by
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1
    (hf.continuousAt.preimage_mem_nhds (Iio_mem_nhds h))
  refine ⟨δ / 2, half_pos hδ, fun v hv => hd ?_⟩
  exact lt_of_le_of_lt hv (half_lt_self hδ)

theorem reverse_mobius {a b c d v u : ℂ} {r : ℝ}
    (hu : ‖u‖ = 1) (hden : (c * v + d) * u + c * r ≠ 0) :
    ((a * v + b) * u + a * r) / ((c * v + d) * u + c * r) =
      P10.mobiusLocal a b c d (v + r • star u) := by
  have hmul : u * star u = 1 := by
    simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu] using Complex.mul_conj u
  have hu0 : u ≠ 0 := by intro he; simp [he] at hu
  have he : ((c * (v + r • star u) + d) * u) = (c * v + d) * u + c * r := by
    simp only [Complex.real_smul]
    linear_combination c * (r : ℂ) * hmul
  have hen : ((a * (v + r • star u) + b) * u) = (a * v + b) * u + a * r := by
    simp only [Complex.real_smul]
    linear_combination a * (r : ℂ) * hmul
  rw [← he, ← hen, mul_div_mul_right _ _ hu0]
  rfl

theorem mobius_analytic_circles (a b c d z : ℂ) {r : ℝ} (hr : 0 < r)
    (hgap : ‖c * z + d‖ ≠ ‖c‖ * r) :
    Nonempty (AnalyticCircles (P10.mobiusLocal a b c d) z r) := by
  rcases lt_or_gt_of_ne hgap with hin | hout
  · obtain ⟨i, hi⟩ := ((rr_tendsto.const_mul ‖c * z + d‖).eventually
      (Iio_mem_nhds (by simpa using hin))).exists
    obtain ⟨δ, hδ, hroom⟩ := centre_room
      (by fun_prop : Continuous fun v : ℂ => ‖c * v + d‖ * rr i) hi
    let G : ℂ → ℂ → ℂ := fun v u =>
      ((a * v + b) * u + a * r) / ((c * v + d) * u + c * r)
    have hn : ∀ v ∈ closedBall z δ, ∀ u ∈ closedBall (0 : ℂ) (rr i),
        (c * v + d) * u + c * r ≠ 0 := by
      intro v hv u hu
      apply affine_den_ne (R := rr i)
      · simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hroom v hv
      · exact mem_closedBall_zero_iff.1 hu
    refine ⟨⟨true, δ, rr i, hδ, one_lt_rr i, G, ?_, ?_, ?_⟩⟩
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      exact fun p hp => hn p.1 hp.1 p.2 hp.2
    · intro v hv
      exact DifferentiableOn.div (by fun_prop) (by fun_prop) (hn v hv)
    · intro v hv u
      apply reverse_mobius (by simpa [mem_sphere, dist_zero_right] using u.property)
      exact hn v hv u.val ((sphere_subset_closedBall).trans
        (closedBall_subset_closedBall (one_lt_rr i).le) u.property)
  · obtain ⟨i, hi⟩ := ((rr_tendsto.const_mul (‖c‖ * r)).eventually
      (Iio_mem_nhds (by simpa using hout))).exists
    obtain ⟨δ, hδ, hroom⟩ := centre_room
      (by fun_prop : Continuous fun v : ℂ => -‖c * v + d‖)
      (show -‖c * z + d‖ < -(‖c‖ * r * rr i) by linarith)
    let G : ℂ → ℂ → ℂ := fun v u => P10.mobiusLocal a b c d (v + r • u)
    have hn : ∀ v ∈ closedBall z δ, ∀ u ∈ closedBall (0 : ℂ) (rr i),
        c * (v + r • u) + d ≠ 0 := by
      intro v hv u hu
      have he : c * (v + r • u) + d = (c * (r : ℂ)) * u + (c * v + d) := by
        simp only [Complex.real_smul]; ring
      rw [he]
      apply affine_den_ne (R := rr i)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        linarith [hroom v hv]
      · exact mem_closedBall_zero_iff.1 hu
    refine ⟨⟨false, δ, rr i, hδ, one_lt_rr i, G, ?_, ?_, ?_⟩⟩
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      exact fun p hp => hn p.1 hp.1 p.2 hp.2
    · intro v hv
      exact DifferentiableOn.div (by fun_prop) (by fun_prop) (hn v hv)
    · intro v hv u
      rfl

end CriticalFK.P60
