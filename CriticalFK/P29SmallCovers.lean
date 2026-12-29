import CriticalFK.P29CoverEstimate

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

/-- Arbitrarily fine image covers of a uniform-scale compact subset of a
horizontal line, with a radius-independent bound for the diameter sum. -/
theorem exists_small_image_cover (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    {E : Set ℝ} (hE : IsCompact E) (y : ℝ) (H M : ℝ≥0)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hballs : ∀ t ∈ E, closedBall (Complex.mk t y) b ⊆ Q)
    (hmetric : ∀ t ∈ E, Complex.mk t y ∈ uniformMetricSet f Q H δ)
    (hstrip : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      imageMeasure f Q {z | dist z.im y ≤ r} ≤ (M : ℝ≥0∞) * ENNReal.ofReal r)
    {U : Set ℝ} (hUopen : IsOpen U) (hEU : E ⊆ U) (hUfin : volume U ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℝ) (r : ℝ), 0 < r ∧
      (∀ t ∈ s, closedBall (Complex.mk t y) r ⊆ Q) ∧
      (fun t : ℝ => f (Complex.mk t y)) '' E ⊆
        ⋃ t ∈ s, f '' closedBall (Complex.mk t y) r ∧
      (∀ t ∈ s, ediam (f '' closedBall (Complex.mk t y) r) ≤ ENNReal.ofReal ε) ∧
      Real.pi * (∑ t ∈ s, diam (f '' closedBall (Complex.mk t y) r)) ^ 2 ≤
        160 * (H : ℝ) ^ 2 * (M : ℝ) * (volume U).toReal := by
  obtain ⟨η, hη, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (hQ.uniformContinuousOn_of_continuous (f.continuousOn.mono hsource)) ε hε
  obtain ⟨d, hd, hdU⟩ := hE.exists_thickening_subset_open hUopen hEU
  obtain ⟨a, ha, haS⟩ := Metric.mem_nhdsWithin_iff.mp hstrip
  let R := min b (min δ (min η (min d a)))
  have hR : 0 < R := lt_min hb (lt_min hδ (lt_min hη (lt_min hd ha)))
  let r := R / 8
  have hr : 0 < r := div_pos hR (by norm_num)
  have hrb : 4 * r ≤ b := by
    have := min_le_left b (min δ (min η (min d a)))
    dsimp [r, R] at *
    linarith
  have hrd : 4 * r ≤ δ := by
    have hh : R ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [r] at *
    linarith
  have hrη : 2 * r < η := by
    have hh : R ≤ η := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    dsimp [r] at *
    linarith
  have hrU : r / 2 ≤ d := by
    have hh : R ≤ d := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    dsimp [r] at *
    linarith
  have hra : 4 * r < a := by
    have hh : R ≤ a := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    dsimp [r] at *
    linarith
  obtain ⟨s, hsE, hsep, hcover⟩ := exists_separated_line_cover hE hr
  have houter : ∀ t ∈ s, closedBall (Complex.mk t y) (4 * r) ⊆ Q :=
    fun t ht => (closedBall_subset_closedBall hrb).trans (hballs t (hsE ht))
  have hinner : ∀ t ∈ s, closedBall (Complex.mk t y) r ⊆ Q :=
    fun t ht => (closedBall_subset_closedBall (by linarith)).trans (houter t ht)
  refine ⟨s, r, hr, hinner, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, htu⟩ := hcover t ht
    exact mem_iUnion₂.mpr ⟨u, hu, mem_image_of_mem f
      (by simpa only [mem_closedBall, horizontal_dist] using htu)⟩
  · intro t ht
    apply ediam_le_of_forall_dist_le
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    apply (hcont u (hinner t ht hu) v (hinner t ht hv) ?_).le
    have hh := dist_triangle u (Complex.mk t y) v
    have hu' := mem_closedBall.mp hu
    have hv' := mem_closedBall.mp hv
    rw [dist_comm v (Complex.mk t y)] at hv'
    linarith
  · apply sum_image_diam_sq_le f hQ hsource hr hsep y H M houter
    · intro t ht
      simpa using metric_of_mem_uniformMetricSet f (hmetric t (hsE ht))
        (by positivity : 0 < 4 * r) hrd ((houter t ht).trans hsource)
    · have hh := haS (show 4 * r ∈ ball (0 : ℝ) a ∩ Ioi 0 from
        ⟨by simpa only [mem_ball, Real.dist_eq, sub_zero,
          abs_of_pos (by positivity : 0 < 4 * r)] using hra,
          show 0 < 4 * r by positivity⟩)
      have hh' := ENNReal.toReal_mono (by finiteness) hh
      simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * r), mul_left_comm,
        mul_assoc] using hh'
    · exact hUfin
    · intro t ht
      exact (ball_subset_ball hrU).trans ((ball_subset_thickening (hsE ht) d).trans hdU)

end CriticalFK.P29
