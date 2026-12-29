import CriticalFK.P29LinePacking

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

/-- Integrating a finite multiplicity bound. -/
theorem sum_measure_le_mul_of_multiplicity {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (A : ι → Set α) (N : ℕ) {U : Set α}
    (hU : MeasurableSet U) (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hsub : ∀ i ∈ s, A i ⊆ U)
    (hcount : ∀ x, (s.filter (fun i => x ∈ A i)).card ≤ N) :
    ∑ i ∈ s, μ (A i) ≤ (N : ℝ≥0∞) * μ U := by
  classical
  have hpoint : ∀ x, (∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤
      U.indicator (fun _ => (N : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      simpa only [Set.indicator_apply, Finset.sum_boole] using
        (show ((s.filter (fun i => x ∈ A i)).card : ℝ≥0∞) ≤ N by
          exact_mod_cast hcount x)
    · rw [indicator_of_notMem hx]
      apply le_of_eq (Finset.sum_eq_zero _)
      intro i hi
      exact indicator_of_notMem (fun h => hx (hsub i hi h)) _
  have hh := lintegral_mono hpoint (μ := μ)
  rw [lintegral_finsetSum s (fun i hi => measurable_const.indicator (hA i hi)),
    lintegral_indicator hU, lintegral_const, Measure.restrict_apply_univ] at hh
  have heq : (∑ i ∈ s, ∫⁻ x, (A i).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ) =
      ∑ i ∈ s, μ (A i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [lintegral_indicator (hA i hi), lintegral_const, Measure.restrict_apply_univ, one_mul]
  rwa [heq] at hh

theorem realPart_dist_le (z w : ℂ) : dist z.re w.re ≤ dist z w := by
  simpa only [dist_eq_norm, Real.norm_eq_abs, Complex.sub_re] using
    Complex.abs_re_le_norm (z - w)

theorem imagPart_dist_le (z w : ℂ) : dist z.im w.im ≤ dist z w := by
  simpa only [dist_eq_norm, Real.norm_eq_abs, Complex.sub_im] using
    Complex.abs_im_le_norm (z - w)

/-- A finite family of enlarged disks centered on a separated horizontal
set has total measure bounded by ten times the enclosing strip's measure. -/
theorem sum_disk_measure_le_strip (μ : Measure ℂ) {s : Finset ℝ} {r : ℝ}
    (hr : 0 < r) (hsep : (↑s : Set ℝ).Pairwise fun x y => r < dist x y)
    (y : ℝ) :
    ∑ t ∈ s, μ (closedBall (Complex.mk t y) (4 * r)) ≤
      10 * μ {z | dist z.im y ≤ 4 * r} := by
  classical
  apply sum_measure_le_mul_of_multiplicity μ s
    (fun t => closedBall (Complex.mk t y) (4 * r)) 10
    (isClosed_le (continuous_dist.comp (Complex.continuous_im.prodMk continuous_const))
      continuous_const).measurableSet
    (fun _ _ => measurableSet_closedBall)
  · intro t _ z hz
    exact (imagPart_dist_le z (Complex.mk t y)).trans (mem_closedBall.mp hz)
  · intro z
    apply (Finset.card_le_card (show
      s.filter (fun t => z ∈ closedBall (Complex.mk t y) (4 * r)) ⊆
        s.filter (fun t => dist t z.re ≤ 4 * r) from ?_)).trans
      (card_nearby_separated_le_ten hr hsep z.re)
    intro t ht
    obtain ⟨ht, hz⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨ht, ?_⟩
    have hh := (realPart_dist_le z (Complex.mk t y)).trans (mem_closedBall.mp hz)
    simpa only [dist_comm] using hh

/-- Applied to image area, overlap is still counted in the original domain
by the pullback measure. -/
theorem sum_image_disk_area_le_strip (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} (hsource : Q ⊆ f.source) {s : Finset ℝ} {r : ℝ}
    (hr : 0 < r) (hsep : (↑s : Set ℝ).Pairwise fun x y => r < dist x y)
    (y : ℝ) (hQ : ∀ t ∈ s, closedBall (Complex.mk t y) (4 * r) ⊆ Q) :
    ∑ t ∈ s, volume (f '' closedBall (Complex.mk t y) (4 * r)) ≤
      10 * imageMeasure f Q {z | dist z.im y ≤ 4 * r} := by
  calc
    _ = ∑ t ∈ s, imageMeasure f Q (closedBall (Complex.mk t y) (4 * r)) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact (imageMeasure_apply f hsource measurableSet_closedBall (hQ t ht)).symm
    _ ≤ _ := sum_disk_measure_le_strip (imageMeasure f Q) hr hsep y

end CriticalFK.P29
