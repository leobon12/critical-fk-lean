import CriticalFK.P29HausdorffBound

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

/-- Exhaustion by closed uniform-scale sets removes the dependence of the
covering argument on the pointwise scale. -/
theorem hausdorff_line_image_le_length (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    {E : Set ℝ} (hE : IsCompact E) (y : ℝ) {K H M : ℝ≥0} (hKH : K < H)
    {b : ℝ} (hb : 0 < b)
    (hbuffer : ∀ z ∈ Q, closedBall z b ⊆ f.source)
    (hballs : ∀ t ∈ E, closedBall (Complex.mk t y) b ⊆ Q)
    (hmetric : ∀ t ∈ E, S16.quarterEccentricity f (Complex.mk t y) ≤ (K : ℝ≥0∞))
    (hstrip : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      imageMeasure f Q {z | dist z.im y ≤ r} ≤ (M : ℝ≥0∞) * ENNReal.ofReal r) :
    Measure.hausdorffMeasure 1 ((fun t : ℝ => f (Complex.mk t y)) '' E) ≤
      ENNReal.ofReal (Real.sqrt (160 * (H : ℝ) ^ 2 * (M : ℝ) * (volume E).toReal / Real.pi)) := by
  let δ (n : ℕ) : ℝ := min b ((n + 1 : ℝ)⁻¹)
  let E' (n : ℕ) : Set ℝ := E ∩
    (fun t : ℝ => Complex.mk t y) ⁻¹' uniformMetricSet f Q H (δ n)
  have hδ (n : ℕ) : 0 < δ n := lt_min hb (by positivity)
  have hδb (n : ℕ) : δ n ≤ b := min_le_left _ _
  have hcompact (n : ℕ) : IsCompact (E' n) := by
    apply hE.inter_right
    exact (isClosed_uniformMetricSet f hQ.isClosed (hδ n).le
      (fun z hz => (closedBall_subset_closedBall (hδb n)).trans (hbuffer z hz)) H).preimage
      (isometry_horizontal y).continuous
  have hanti : Antitone δ := by
    intro m n hmn
    apply min_le_min_left
    apply inv_anti₀ (by positivity)
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hmono : Monotone E' := by
    intro m n hmn t ht
    exact ⟨ht.1, uniformMetricSet_antitone f Q H (hanti hmn) ht.2⟩
  have hexhaust : E = ⋃ n, E' n := by
    apply Subset.antisymm
    · intro t ht
      have htQ := hballs t ht (mem_closedBall_self hb.le)
      obtain ⟨n, hn⟩ := exists_uniform_scale f htQ hb (hbuffer _ htQ)
        (hmetric t ht) hKH
      exact mem_iUnion.mpr ⟨n, ht, hn⟩
    · exact iUnion_subset (fun n => inter_subset_left)
  have himono : Monotone (fun n => (fun t : ℝ => f (Complex.mk t y)) '' E' n) :=
    fun _ _ hmn => image_mono (hmono hmn)
  conv_lhs => rw [hexhaust, image_iUnion, himono.measure_iUnion]
  apply iSup_le
  intro n
  have hh := hausdorff_image_le_length f hQ hsource (hcompact n) y H M hb (hδ n)
    (fun t ht => hballs t ht.1) (fun _ ht => ht.2) hstrip
  apply hh.trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ENNReal.toReal_mono hE.measure_ne_top
  exact measure_mono inter_subset_left

/-- Compact null subsets of a good line have null image length. -/
theorem hausdorff_line_image_null (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    {E : Set ℝ} (hE : IsCompact E) (y : ℝ) {K H M : ℝ≥0} (hKH : K < H)
    {b : ℝ} (hb : 0 < b)
    (hbuffer : ∀ z ∈ Q, closedBall z b ⊆ f.source)
    (hballs : ∀ t ∈ E, closedBall (Complex.mk t y) b ⊆ Q)
    (hmetric : ∀ t ∈ E, S16.quarterEccentricity f (Complex.mk t y) ≤ (K : ℝ≥0∞))
    (hstrip : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      imageMeasure f Q {z | dist z.im y ≤ r} ≤ (M : ℝ≥0∞) * ENNReal.ofReal r)
    (hnull : volume E = 0) :
    Measure.hausdorffMeasure 1 ((fun t : ℝ => f (Complex.mk t y)) '' E) = 0 := by
  have hh := hausdorff_line_image_le_length f hQ hsource hE y hKH hb
    hbuffer hballs hmetric hstrip
  simpa only [hnull, ENNReal.toReal_zero, mul_zero, zero_div, Real.sqrt_zero,
    ENNReal.ofReal_zero, nonpos_iff_eq_zero] using hh

end CriticalFK.P29
