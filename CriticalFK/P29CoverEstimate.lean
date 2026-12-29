import CriticalFK.P29Overlap
import CriticalFK.P29DiskDiameter
import Mathlib.Algebra.Order.Chebyshev

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Cauchy--Schwarz turns the disk area estimate and the one-dimensional
packing count into a bound independent of the covering radius. -/
theorem sum_image_diam_sq_le (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    {s : Finset ℝ} {r : ℝ} (hr : 0 < r)
    (hsep : (↑s : Set ℝ).Pairwise fun x y => r < dist x y)
    (y : ℝ) (H M : ℝ≥0)
    (hballs : ∀ t ∈ s, closedBall (Complex.mk t y) (4 * r) ⊆ Q)
    (hmetric : ∀ t ∈ s, S16.outerRadius f (Complex.mk t y) r ≤
      (H : ℝ≥0∞) * S16.innerRadius f (Complex.mk t y) (4 * r))
    (hstrip : (imageMeasure f Q {z | dist z.im y ≤ 4 * r}).toReal ≤ 4 * (M : ℝ) * r)
    {U : Set ℝ} (hUfin : volume U ≠ ⊤)
    (hU : ∀ t ∈ s, ball t (r / 2) ⊆ U) :
    Real.pi * (∑ t ∈ s, diam (f '' closedBall (Complex.mk t y) r)) ^ 2 ≤
      160 * (H : ℝ) ^ 2 * (M : ℝ) * (volume U).toReal := by
  let D : ℝ → ℝ := fun t => diam (f '' closedBall (Complex.mk t y) r)
  let A : ℝ → ℝ := fun t => (volume (f '' closedBall (Complex.mk t y) (4 * r))).toReal
  have hμ : IsFiniteMeasure (imageMeasure f Q) :=
    isFiniteMeasure_imageMeasure f hQ hsource
  have hAfin : ∀ t ∈ s, volume (f '' closedBall (Complex.mk t y) (4 * r)) ≠ ⊤ := by
    intro t ht
    exact ((isCompact_closedBall _ _).image_of_continuousOn
      (f.continuousOn.mono ((hballs t ht).trans hsource))).measure_ne_top
  have hsum : ∑ t ∈ s, A t ≤ 40 * (M : ℝ) * r := by
    have hh := ENNReal.toReal_mono (by finiteness)
      (sum_image_disk_area_le_strip f hsource hr hsep y hballs)
    rw [ENNReal.toReal_sum hAfin, ENNReal.toReal_mul] at hh
    norm_num only [ENNReal.toReal_ofNat] at hh
    dsimp only [A]
    nlinarith
  have hD : ∀ t ∈ s, Real.pi * D t ^ 2 ≤ 4 * (H : ℝ) ^ 2 * A t := by
    intro t ht
    exact image_disk_diam_sq_le_area f hr ((hballs t ht).trans hsource) (hmetric t ht)
  have hcard := card_mul_le_volume_of_separated hr hsep hUfin hU
  calc
    Real.pi * (∑ t ∈ s, D t) ^ 2 ≤
        Real.pi * ((s.card : ℝ) * ∑ t ∈ s, D t ^ 2) :=
      mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := s) (f := D)) Real.pi_pos.le
    _ = (s.card : ℝ) * ∑ t ∈ s, Real.pi * D t ^ 2 := by
      simp only [← Finset.mul_sum]
      ring
    _ ≤ (s.card : ℝ) * ∑ t ∈ s, 4 * (H : ℝ) ^ 2 * A t :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hD) (Nat.cast_nonneg _)
    _ = 4 * (H : ℝ) ^ 2 * s.card * ∑ t ∈ s, A t := by rw [← Finset.mul_sum]; ring
    _ ≤ 4 * (H : ℝ) ^ 2 * s.card * (40 * (M : ℝ) * r) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (160 * (H : ℝ) ^ 2 * (M : ℝ)) * ((s.card : ℝ) * r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)

theorem horizontal_dist (a b y : ℝ) :
    dist (Complex.mk a y) (Complex.mk b y) = dist a b := by
  simp [Complex.dist_mk, Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem isometry_horizontal (y : ℝ) : Isometry (fun t : ℝ => Complex.mk t y) :=
  Isometry.of_dist_eq (fun a b => horizontal_dist a b y)

end CriticalFK.P29
