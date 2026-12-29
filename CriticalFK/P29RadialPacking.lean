import CriticalFK.P29Overlap

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

def radialOverlap (A : ℝ) : ℕ := ⌈2 * (A + 1)⌉₊

theorem card_nearby_separated_le_radial {s : Finset ℝ} {r A : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A)
    (hsep : (↑s : Set ℝ).Pairwise fun x y => r < dist x y) (a : ℝ) :
    (s.filter (fun x => dist x a ≤ A * r)).card ≤ radialOverlap A := by
  let t := s.filter (fun x => dist x a ≤ A * r)
  have htsep : (↑t : Set ℝ).Pairwise fun x y => r < dist x y :=
    hsep.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
  have hsub : ∀ x ∈ t, ball x (r / 2) ⊆ ball a ((A + 1) * r) := by
    intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := mem_ball.mp hy
    have ht := dist_triangle y x a
    exact mem_ball.mpr (by nlinarith)
  have hh := card_mul_le_volume_of_separated hr htsep
    (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top) hsub
  rw [Real.volume_ball, ENNReal.toReal_ofReal (by positivity)] at hh
  have hc : (t.card : ℝ) ≤ 2 * (A + 1) := by nlinarith
  have hceil : 2 * (A + 1) ≤ (radialOverlap A : ℝ) := Nat.le_ceil _
  exact_mod_cast hc.trans hceil

theorem radial_sum_disk_measure_le_strip (μ : Measure ℂ) {s : Finset ℝ} {r A : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A)
    (hsep : (↑s : Set ℝ).Pairwise fun x y => r < dist x y) (y : ℝ) :
    ∑ t ∈ s, μ (closedBall (Complex.mk t y) (A * r)) ≤
      (radialOverlap A : ℝ≥0∞) * μ {z | dist z.im y ≤ A * r} := by
  apply sum_measure_le_mul_of_multiplicity μ s
    (fun t => closedBall (Complex.mk t y) (A * r)) (radialOverlap A)
    (isClosed_le (continuous_dist.comp (Complex.continuous_im.prodMk continuous_const))
      continuous_const).measurableSet
    (fun _ _ => measurableSet_closedBall)
  · intro t _ z hz
    exact (imagPart_dist_le z (Complex.mk t y)).trans (mem_closedBall.mp hz)
  · intro z
    apply (Finset.card_le_card (show
      s.filter (fun t => z ∈ closedBall (Complex.mk t y) (A * r)) ⊆
        s.filter (fun t => dist t z.re ≤ A * r) from ?_)).trans
      (card_nearby_separated_le_radial hr hA hsep z.re)
    intro t ht
    obtain ⟨ht, hz⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨ht, ?_⟩
    have hh := (realPart_dist_le z (Complex.mk t y)).trans (mem_closedBall.mp hz)
    simpa only [dist_comm] using hh

theorem radial_sum_image_disk_area_le_strip (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} (hsource : Q ⊆ f.source) {s : Finset ℝ} {r A : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A)
    (hsep : (↑s : Set ℝ).Pairwise fun x y => r < dist x y)
    (y : ℝ) (hQ : ∀ t ∈ s, closedBall (Complex.mk t y) (A * r) ⊆ Q) :
    ∑ t ∈ s, volume (f '' closedBall (Complex.mk t y) (A * r)) ≤
      (radialOverlap A : ℝ≥0∞) * imageMeasure f Q {z | dist z.im y ≤ A * r} := by
  calc
    _ = ∑ t ∈ s, imageMeasure f Q (closedBall (Complex.mk t y) (A * r)) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact (imageMeasure_apply f hsource measurableSet_closedBall (hQ t ht)).symm
    _ ≤ _ := radial_sum_disk_measure_le_strip (imageMeasure f Q) hr hA hsep y

end CriticalFK.P29
