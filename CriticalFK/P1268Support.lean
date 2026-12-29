import CriticalFK.P511Topology
import CriticalFK.P511Normalization
import Mathlib.MeasureTheory.Measure.Support

/-! P1268: almost every point of a joint tangent limit is a limit of actual
finite readings. The support of the limit replaces a Skorokhod coupling. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1268

/-- Neighbourhoods of support points are eventually charged by the laws. -/
lemma ball_charged {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {ν : ℕ → Measure E} {μ : Measure E} (h : S03.WeakLimit ν μ) {x : E}
    (hx : x ∈ μ.support) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 0 < ν n (Metric.ball x ε) := by
  have := h.2.1
  have h0 : ∀ y, 0 ≤ max 0 (1 - dist y x / ε) := fun y => le_max_left _ _
  let f : BoundedContinuousFunction E ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun y => max 0 (1 - dist y x / ε))
      (by fun_prop) 1 (fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]
        exact max_le zero_le_one (by linarith [div_nonneg (dist_nonneg (x := y) (y := x)) hε.le]))
  have hf : ∀ y, y ∈ Metric.ball x ε ↔ f y ≠ 0 := by
    intro y
    change _ ↔ max 0 (1 - dist y x / ε) ≠ 0
    rw [Metric.mem_ball, ← div_lt_one hε, ← (h0 y).lt_iff_ne', lt_max_iff]
    simp
  have hs : Function.support f = Metric.ball x ε := by ext y; exact (hf y).symm
  have h1 : 0 ≤ (f : E → ℝ) := h0
  have hi : 0 < ∫ y, f y ∂μ := by
    rw [integral_pos_iff_support_of_nonneg h1 (f.integrable μ), hs]
    exact (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hε)
  filter_upwards [(h.2.2 f).eventually_const_lt hi] with n hn
  have := h.1 n
  rwa [integral_pos_iff_support_of_nonneg h1 (f.integrable _), hs] at hn

/-- If the laws are images of measures `Q n` under readings `R n`, and `Q n` is
carried by `G n`, almost every point of a weak limit is a limit of readings
of points of `G n`. -/
theorem ae_limit_of_readings {E Z : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [Nonempty Z]
    {Q : ℕ → Measure Z} {R : ℕ → Z → E} (hR : ∀ n, Measurable (R n))
    {G : ℕ → Set Z} (hG : ∀ n, Q n (G n)ᶜ = 0) {μ : Measure E}
    (h : S03.WeakLimit (fun n => (Q n).map (R n)) μ) :
    ∀ᵐ x ∂μ, ∃ z : ℕ → Z, (∀ᶠ n in atTop, z n ∈ G n) ∧
      Tendsto (fun n => R n (z n)) atTop (𝓝 x) := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  have hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ z ∈ G n, dist (R n z) x < ε := by
    intro ε hε
    filter_upwards [ball_charged h hx hε] with n hn
    rw [Measure.map_apply (hR n) Metric.isOpen_ball.measurableSet] at hn
    by_contra hc
    push Not at hc
    refine hn.ne' (measure_mono_null (fun z hz => ?_) (hG n))
    exact fun hg => (hc z hg).not_gt hz
  have hz : ∀ n, ∃ z : Z, (G n).Nonempty → z ∈ G n ∧ ∀ y ∈ G n,
      dist (R n z) x < dist (R n y) x + 1 / ((n : ℝ) + 1) := by
    intro n
    by_cases hg : (G n).Nonempty
    · have hbd : BddBelow ((fun y => dist (R n y) x) '' G n) :=
        ⟨0, by rintro _ ⟨y, _, rfl⟩; exact dist_nonneg⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, h1⟩ := Real.lt_sInf_add_pos (hg.image fun y => dist (R n y) x)
        (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
      exact ⟨z, fun _ => ⟨hz, fun y hy => h1.trans_le
        (by gcongr; exact csInf_le hbd ⟨y, hy, rfl⟩)⟩⟩
    · exact ⟨Classical.arbitrary Z, fun h => (hg h).elim⟩
  choose z hz using hz
  refine ⟨z, ?_, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  · filter_upwards [hb 1 one_pos] with n ⟨y, hy, _⟩
    exact (hz n ⟨y, hy⟩).1
  · filter_upwards [hb (ε / 2) (half_pos hε),
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hε)]
      with n ⟨y, hy, h1⟩ h2
    linarith [(hz n ⟨y, hy⟩).2 y hy]

lemma typicalLaw_levels {Ω : Type*} [MeasurableSpace Ω] (c : S20.ScaleParameters)
    (E : S20.MainExperiment Ω) (n : ℕ) :
    S20.typicalLaw c E n {z | z.2 ∈ S20.logLevels c (E.parameters n)}ᶜ = 0 := by
  have he : ({z | z.2 ∈ S20.logLevels c (E.parameters n)}ᶜ :
      Set ((Ω × (Fin c.moment → ℤ)) × ℤ)) =
      univ ×ˢ {l | l ∉ S20.logLevels c (E.parameters n)} := by ext; simp
  have h0 : S20.uniformOn (S20.logLevels c (E.parameters n))
      {l | l ∉ S20.logLevels c (E.parameters n)} = 0 := by
    simp [S20.uniformOn, Measure.finsetSum_apply, Set.indicator_apply]
  have := P395.uniformOn_finite (S20.logLevels c (E.parameters n))
  rw [he, S20.typicalLaw, Measure.prod_prod, h0, mul_zero]

/-- Almost every joint limit is a limit of actual finite observations, at
levels of the logarithmic scale interval. -/
theorem extraction_readings (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval φ : ℕ → ℕ)
    (μ : Measure (I01.MainTangentArray c.moment))
    (h : I01.IsMainTangentExtraction c buffers s interval φ μ) :
    ∀ᵐ w ∂μ, ∃ (X : ℕ → S20.IntegerPath) (t : ℕ → Fin c.moment → ℤ) (l : ℕ → ℤ),
      (∀ᶠ n in atTop, l n ∈ S20.logLevels c (s (φ n))) ∧
      ∀ (k : ℤ) (a : Fin c.moment), Tendsto (fun n => S20.observeTangent (X n) (t n a)
        (S20.tangentTime (s (φ n)) (Real.log c.shellRatio * (l n + k : ℤ)))
        (S20.tangentPerimeter (s (φ n)) (Real.log c.shellRatio * (l n + k : ℤ)))) atTop
          (𝓝 (w k a)) := by
  by_cases hZ : Nonempty ((I01.FiniteBalancedSample × (Fin c.moment → ℤ)) × ℤ)
  · filter_upwards [ae_limit_of_readings
      (fun n => P511.shiftedReading_measurable c buffers s interval (φ n))
      (fun n => typicalLaw_levels c (I01.mainExperiment c buffers s interval) (φ n)) h.2.2]
      with w ⟨z, hz, hw⟩
    refine ⟨fun n => (z n).1.1.path, fun n => (z n).1.2, fun n => (z n).2, hz, fun k a => ?_⟩
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hw k) a
  · exfalso
    have := not_nonempty_iff.mp hZ
    have hp := h.2.1
    have h1 := h.2.2.2.2 (BoundedContinuousFunction.const _ (1 : ℝ))
    have h2 : ∀ n, I01.mainShiftLaw c buffers s interval (φ n) = 0 := by
      intro n
      rw [I01.mainShiftLaw, Measure.eq_zero_of_isEmpty (S20.typicalLaw _ _ _), Measure.map_zero]
    simp [h2] at h1

end CriticalFK.P1268
