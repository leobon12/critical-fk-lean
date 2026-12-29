import CriticalFK.P386Crossing
import CriticalFK.S19StatementsAssembly
import NV1Evidence
import LQGMetric.Papers.DFGPS.L2_9ProofMeas

/-! P386: the median of the crossing length against the cold boxes (page 173).
No independence of the boxes and no measurability of the crossing infimum beyond
the one contained in `IsMedian` is used. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P386
open S19 SupercriticalLQGUniqueness

/-- Heat versions which are measurable for every sample, with medians. -/
theorem exists_measurable_family {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → LQGMetric.DistC)
    (hh : IsNormalizedWholePlaneGFF h P) (ξ : Ioi (0 : ℝ)) :
    ∃ (X : ℝ → Ω → C(ℂ, ℝ)) (m : ℝ → ℝ≥0∞), (∀ ε, Measurable (X ε)) ∧
      ∀ ε : ℝ, ∀ hε : 0 < ε,
        (∀ z : ℂ, ∀ᵐ ω ∂P,
          Tendsto (fun n : ℕ => h ω (positiveHeatTrunc
            ⟨ε ^ 2 / 2, div_pos (pow_pos hε 2) two_pos⟩ z n)) atTop (𝓝 (X ε ω z))) ∧
        IsMedian P (fun ω => lfppCrossingLength ξ (X ε ω)) (m ε) := by
  obtain ⟨X, m, hX⟩ := exists_exponent_witness_family P h hh ξ
  have hG : ∀ ε, 0 < ε → AEMeasurable (X ε) P := by
    intro ε hε
    have hm : ∀ z, AEMeasurable (fun ω => X ε ω z) P := fun z =>
      aemeasurable_of_tendsto_metrizable_ae atTop
        (fun n => ((LQGMetric.measurable_evalDist _).comp hh.1.measurable).aemeasurable)
        ((hX ε hε).1 z)
    have key : @Measurable (NullMeasurableSpace Ω P) C(ℂ, ℝ) _ _ (X ε) := by
      refine (ContinuousMap.measurable_iff_eval (Z := NullMeasurableSpace Ω P)).2 fun z => ?_
      have h1 : NullMeasurable (fun ω => X ε ω z) P := (hm z).nullMeasurable
      exact fun s hs => h1 hs
    have h2 : NullMeasurable (X ε) P := fun s hs => key hs
    exact h2.aemeasurable
  refine ⟨fun ε => if hε : 0 < ε then (hG ε hε).mk (X ε) else fun _ => 0, m, fun ε => ?_,
    fun ε hε => ?_⟩
  · by_cases hε : 0 < ε
    · simp only [hε, dite_eq_left]; exact (hG ε hε).measurable_mk
    · simp only [hε, dite_eq_right, not_false_iff]; exact measurable_const
  · simp only [hε, dite_eq_left]
    have he := (hG ε hε).ae_eq_mk
    obtain ⟨h1, h2, h3, h4⟩ := hX ε hε
    have hL : (fun ω => lfppCrossingLength ξ (X ε ω)) =ᵐ[P]
        fun ω => lfppCrossingLength ξ ((hG ε hε).mk (X ε) ω) :=
      he.mono fun ω hω => by simp only [hω]
    refine ⟨fun z => ?_, h2.congr hL, ?_, ?_⟩
    · filter_upwards [h1 z, he] with ω a b
      rwa [← b]
    · refine h3.trans_eq (measure_congr (hL.mono fun ω hω => ?_))
      exact congrArg (· ≤ m ε) hω
    · refine h4.trans_eq (measure_congr (hL.mono fun ω hω => ?_))
      exact congrArg (m ε ≤ ·) hω

theorem MedianExponentBound_of (h1 : CriticalFK.S19.U10_1_coldboxes) :
    CriticalFK.S19.MedianExponentBound := by
  intro ξ hξ t ht ht2
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := exists_normalizedGFF
  obtain ⟨X, m, hXm, hX⟩ := exists_measurable_family P h hh ξ
  have hcold := h1 P h hh X hXm (fun ε hε z => (hX ε hε).1 z) t ht ht2 (1 / 2) (by norm_num)
  have hup := hξ P h hh X m hX
  by_contra hcon
  rw [not_le] at hcon
  set δ := (1 - 2 * ξ.val - t * ξ.val) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsmall : Tendsto (fun ε : ℝ => ε ^ δ) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto
    rw [Real.zero_rpow hδ.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨-, hu⟩, hc, hs, hε⟩ := ((hup δ hδ).and
    ((hcold.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 2⁻¹ by simp))).and
    ((hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
      self_mem_nhdsWithin))).exists
  have hε : 0 < ε := hε
  have hlow : ENNReal.ofReal (ε ^ (t * ξ.val) / 2) ≤ m ε := by
    by_contra hlt
    rw [not_le] at hlt
    refine absurd ((hX ε hε).2.2.1.trans (measure_mono fun ω hω => ?_)) (not_le.2 hc)
    by_contra hω2
    exact absurd ((crossing_lower hε ξ.2 (X ε ω) (not_lt.1 hω2)).trans hω) (not_le.2 hlt)
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlow.trans hu)
  have h4 : 1 - ξ.val * 2 - δ = t * ξ.val + δ := by simp only [δ]; ring
  rw [h4, Real.rpow_add hε] at h3
  have := Real.rpow_pos_of_pos hε (t * ξ.val)
  nlinarith

end CriticalFK.P386
