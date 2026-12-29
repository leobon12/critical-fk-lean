import CriticalFK.P29RadialPacking
import CriticalFK.P29RadialRadii
import Mathlib.Algebra.Order.Chebyshev

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

def radialLengthConstant (A : ℝ) (H : ℝ≥0) : ℝ :=
  4 * (H : ℝ) ^ 2 * (radialOverlap A : ℝ) * A

/-- Cauchy--Schwarz turns the disk area estimate and the one-dimensional
packing count into a bound independent of the covering radius. -/
theorem radial_sum_image_diam_sq_le (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    {s : Finset ℝ} {r : ℝ} (hr : 0 < r)
    (hsep : (↑s : Set ℝ).Pairwise fun x y => r < dist x y)
    (y : ℝ) {A δ : ℝ} (hA : 1 ≤ A) (H M : ℝ≥0) (hrδ : A * r ≤ δ)
    (hballs : ∀ t ∈ s, closedBall (Complex.mk t y) (A * r) ⊆ Q)
    (hmetric : ∀ t ∈ s, Complex.mk t y ∈ radialScaleSet f Q A H δ)
    (hstrip : (imageMeasure f Q {z | dist z.im y ≤ A * r}).toReal ≤ A * (M : ℝ) * r)
    {U : Set ℝ} (hUfin : volume U ≠ ⊤)
    (hU : ∀ t ∈ s, ball t (r / 2) ⊆ U) :
    Real.pi * (∑ t ∈ s, diam (f '' closedBall (Complex.mk t y) r)) ^ 2 ≤
      radialLengthConstant A H * (M : ℝ) * (volume U).toReal := by
  let D : ℝ → ℝ := fun t => diam (f '' closedBall (Complex.mk t y) r)
  let V : ℝ → ℝ := fun t => (volume (f '' closedBall (Complex.mk t y) (A * r))).toReal
  have hμ : IsFiniteMeasure (imageMeasure f Q) :=
    isFiniteMeasure_imageMeasure f hQ hsource
  have hAfin : ∀ t ∈ s, volume (f '' closedBall (Complex.mk t y) (A * r)) ≠ ⊤ := by
    intro t ht
    exact ((isCompact_closedBall _ _).image_of_continuousOn
      (f.continuousOn.mono ((hballs t ht).trans hsource))).measure_ne_top
  have hsum : ∑ t ∈ s, V t ≤ (radialOverlap A : ℝ) * A * (M : ℝ) * r := by
    have hh := ENNReal.toReal_mono (by finiteness)
      (radial_sum_image_disk_area_le_strip f hsource hr (by linarith) hsep y hballs)
    rw [ENNReal.toReal_sum hAfin, ENNReal.toReal_mul] at hh
    simp only [ENNReal.toReal_natCast] at hh
    dsimp only [V]
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hstrip (Nat.cast_nonneg (radialOverlap A))])
  have hD : ∀ t ∈ s, Real.pi * D t ^ 2 ≤ 4 * (H : ℝ) ^ 2 * V t := by
    intro t ht
    exact radial_image_disk_diam_sq_le_area f (by linarith) H.coe_nonneg
      (hmetric t ht) hr hrδ ((hballs t ht).trans hsource)
  have hcard := card_mul_le_volume_of_separated hr hsep hUfin hU
  calc
    Real.pi * (∑ t ∈ s, D t) ^ 2 ≤
        Real.pi * ((s.card : ℝ) * ∑ t ∈ s, D t ^ 2) :=
      mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := s) (f := D)) Real.pi_pos.le
    _ = (s.card : ℝ) * ∑ t ∈ s, Real.pi * D t ^ 2 := by
      simp only [← Finset.mul_sum]
      ring
    _ ≤ (s.card : ℝ) * ∑ t ∈ s, 4 * (H : ℝ) ^ 2 * V t :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hD) (Nat.cast_nonneg _)
    _ = 4 * (H : ℝ) ^ 2 * s.card * ∑ t ∈ s, V t := by rw [← Finset.mul_sum]; ring
    _ ≤ 4 * (H : ℝ) ^ 2 * s.card * ((radialOverlap A : ℝ) * A * (M : ℝ) * r) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (radialLengthConstant A H * (M : ℝ)) * ((s.card : ℝ) * r) := by dsimp [radialLengthConstant]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by dsimp [radialLengthConstant]; positivity)

end CriticalFK.P29
