import CriticalFK.S09StatementsSampling
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # P180: uniform small balls for weakly convergent finite measures -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P180

/-- A finite measure without an atom at `z` has small closed balls around `z`. -/
theorem exists_small_ball {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (z : Y) (hz : ν {z} = 0) {e : ℝ≥0∞} (he : 0 < e) :
    ∃ r > 0, ν (Metric.closedBall z (3 * r)) < e := by
  have h := tendsto_measure_cthickening_of_isClosed (μ := ν) (s := {z})
    ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
  rw [hz] at h
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ν (Metric.cthickening r {z}) < e :=
    (h.mono_left nhdsWithin_le_nhds).eventually_lt_const he
  obtain ⟨r, hr, hr0⟩ := (h2.and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  refine ⟨r / 3, by positivity, ?_⟩
  rwa [mul_div_cancel₀ r three_ne_zero, ← Metric.cthickening_singleton z hr0.le]

/-- A continuous cutoff: one on `closedBall z (2 r)`, zero outside `closedBall z (3 r)`. -/
def cutoff {Y : Type} [MetricSpace Y] (z : Y) (r : ℝ) (x : Y) : ℝ :=
  max 0 (min 1 (3 - dist x z / r))

theorem UniformSmallBalls_of : CriticalFK.S09.UniformSmallBalls := by
  intro Y _ _ _ _ μ ν hμν hat ε hε
  obtain ⟨hμ, hν, hlim⟩ := hμν
  have he : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  choose r hr0 hr using fun z => exists_small_ball ν z (hat z) he
  have hcont : ∀ z, Continuous (cutoff z (r z)) := fun z => by unfold cutoff; fun_prop
  have h0 : ∀ z x, 0 ≤ cutoff z (r z) x := fun z x => le_max_left _ _
  have h1 : ∀ z x, cutoff z (r z) x ≤ 1 := fun z x => max_le zero_le_one (min_le_left _ _)
  have hint : ∀ z (m : Measure Y) [IsFiniteMeasure m], Integrable (cutoff z (r z)) m :=
    fun z m _ => Integrable.of_bound (hcont z).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h0 z x)]; exact h1 z x)
  -- the cutoff dominates the measure of the inner ball
  have hlow : ∀ z (m : Measure Y) [IsFiniteMeasure m],
      m (Metric.closedBall z (2 * r z)) ≤ ENNReal.ofReal (∫ x, cutoff z (r z) x ∂m) := by
    intro z m _
    rw [ofReal_integral_eq_lintegral_ofReal (hint z m) (Eventually.of_forall (h0 z)),
      ← lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
    refine lintegral_mono (indicator_le fun x hx => ?_)
    have hd : dist x z / r z ≤ 2 := (div_le_iff₀ (hr0 z)).mpr (Metric.mem_closedBall.mp hx)
    have : cutoff z (r z) x = 1 := by
      unfold cutoff
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simp [this]
  have hup : ∀ z, ∫ x, cutoff z (r z) x ∂ν < ε := by
    intro z
    have h : ENNReal.ofReal (∫ x, cutoff z (r z) x ∂ν) ≤ ν (Metric.closedBall z (3 * r z)) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint z ν) (Eventually.of_forall (h0 z)),
        ← lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ Metric.closedBall z (3 * r z)
      · rw [indicator_of_mem hx]
        exact ENNReal.ofReal_le_one.mpr (h1 z x)
      · have hd : 3 < dist x z / r z :=
          (lt_div_iff₀ (hr0 z)).mpr (by simpa [Metric.mem_closedBall] using hx)
        have : cutoff z (r z) x = 0 := by
          unfold cutoff
          exact max_eq_left ((min_le_right _ _).trans (by linarith))
        simp [this]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (h.trans_lt (hr z))
  have hev : ∀ z, ∀ᶠ n in atTop, ∫ x, cutoff z (r z) x ∂μ n < ε := fun z =>
    (hlim _ (hcont z) ((Metric.isBounded_Icc (0 : ℝ) 1).subset
      (range_subset_iff.mpr fun x => ⟨h0 z x, h1 z x⟩))).eventually_lt_const (hup z)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z => Metric.ball z (r z))
    (fun z => Metric.isOpen_ball) fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr0 x)⟩
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ > 0, ∀ z ∈ t, ρ ≤ r z := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨z, _, hz⟩ := t.exists_min_image r hne
      exact ⟨r z, hr0 z, hz⟩
  have hsub : ∀ y, ∃ z ∈ t, Metric.closedBall y ρ ⊆ Metric.closedBall z (2 * r z) := by
    intro y
    obtain ⟨z, hz, hy⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    refine ⟨z, hz, Metric.closedBall_subset_closedBall' ?_⟩
    have := hρ z hz
    have := Metric.mem_ball.mp hy
    linarith
  have key : ∀ (m : Measure Y) [IsFiniteMeasure m],
      (∀ z ∈ t, ∫ x, cutoff z (r z) x ∂m < ε) →
      ∀ y, m (Metric.closedBall y ρ) < ENNReal.ofReal ε := by
    intro m _ hm y
    obtain ⟨z, hz, hs⟩ := hsub y
    exact ((measure_mono hs).trans (hlow z m)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (hm z hz))
  refine ⟨ρ, hρ0, key ν fun z _ => hup z, ?_⟩
  filter_upwards [(Finset.eventually_all t).mpr fun z _ => hev z] with n hn
  have := hμ n
  exact key (μ n) hn

end CriticalFK.P180
