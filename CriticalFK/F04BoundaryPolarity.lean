import CriticalFK.F04PointPolarity
import CriticalFK.F04ExitMeasurability

/-! # The raw process stays a positive distance from each axis on compact times.

The distance is path-dependent. Both values and left limits are covered.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Boundary

lemma left_limit_mem_closed_range {w : ℝ≥0 → ℝ} (hw : IsCadlag w)
    {t M : ℝ≥0} (ht : t ≤ M) :
    Function.leftLim w t ∈ closure (w '' Icc 0 M) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [leftLim_eq_of_eq_bot _ (show 𝓝[<] (0 : ℝ≥0) = ⊥ by simp)]
    exact subset_closure ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hl : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ≥0) + 1)) atTop (𝓝[<] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, .of_forall fun n => tsub_lt_self (pos_iff_ne_zero.mpr ht0) (by positivity)⟩
    simpa only [tsub_zero] using (tendsto_const_nhds (x := t)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  apply isClosed_closure.mem_of_tendsto ((hw.tendsto_nhdsLT_leftLim t).comp hl)
  exact .of_forall fun n => subset_closure
    ⟨t - 1 / ((n : ℝ≥0) + 1), ⟨zero_le, tsub_le_self.trans ht⟩, rfl⟩

lemma separated_of_not_mem_closure {w : ℝ≥0 → ℝ} {a : ℝ} {M : ℝ≥0}
    (ha : a ∉ closure (w '' Icc 0 M)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ M, ε ≤ |w t - a| := by
  rw [Metric.mem_closure_iff] at ha
  push Not at ha
  obtain ⟨ε, hε, h⟩ := ha
  refine ⟨ε, hε, fun t ht => ?_⟩
  simpa only [Real.dist_eq, abs_sub_comm] using h (w t) ⟨t, ⟨zero_le, ht⟩, rfl⟩

theorem scalar_avoids_all_times {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX : MoT.Lev.IsLevy X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hc : ∀ ω, IsCadlag (fun t => X t ω))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (cauchyTimeScale t)) P)
    {a : ℝ} (ha : a ≠ 0) :
    ∀ᵐ ω ∂P, (∀ t, X t ω ≠ a ∧ Function.leftLim (fun s => X s ω) t ≠ a) ∧
      ∀ M : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ M, ε ≤ |X t ω - a| := by
  have hn : ∀ n : ℕ, ∀ᵐ ω ∂P,
      a ∉ closure ((fun t => X t ω) '' Icc 0 (n : ℝ≥0)) := by
    intro n
    apply ae_iff.mpr
    simpa only [not_not] using (Polarity.compact_range_avoids hX hJ
      (fun ω => (hc ω).isRightContinuous) hLaw ha n)
  filter_upwards [ae_all_iff.mpr hn] with ω hω
  have hall : ∀ M : ℝ≥0, a ∉ closure ((fun t => X t ω) '' Icc 0 M) := by
    intro M
    obtain ⟨n, hn⟩ := exists_nat_ge M
    exact fun h => hω n (closure_mono (image_mono (Icc_subset_Icc le_rfl hn)) h)
  refine ⟨fun t => ⟨?_, ?_⟩, fun M => separated_of_not_mem_closure (hall M)⟩
  · intro he
    exact hall t (he ▸ subset_closure ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩)
  · intro he
    exact hall t (he ▸ left_limit_mem_closed_range (hc ω) le_rfl)

theorem raw_axes_avoided {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    ∀ᵐ w ∂P,
      (∀ t, z.1 + (w.val t).1 ≠ 0 ∧ z.2 + (w.val t).2 ≠ 0 ∧
        z.1 + Function.leftLim (fun s => (w.val s).1) t ≠ 0 ∧
        z.2 + Function.leftLim (fun s => (w.val s).2) t ≠ 0) ∧
      ∀ M : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ M,
        ε ≤ |z.1 + (w.val t).1| ∧ ε ≤ |z.2 + (w.val t).2| := by
  letI := hP.1
  have hJ := measurable_cadlag_evaluation.comp measurable_swap
  have hL := scalar_avoids_all_times hP.2.1 hJ.fst
    (fun w => w.2.continuous_comp continuous_fst) hP.2.2.2.2.1
    (a := -z.1) (neg_ne_zero.mpr (ne_of_gt hz.1))
  have hR := scalar_avoids_all_times hP.2.2.1 hJ.snd
    (fun w => w.2.continuous_comp continuous_snd) hP.2.2.2.2.2
    (a := -z.2) (neg_ne_zero.mpr (ne_of_gt hz.2))
  filter_upwards [hL, hR] with w hL hR
  constructor
  · intro t
    rcases hL.1 t with ⟨hl, hl'⟩
    rcases hR.1 t with ⟨hr, hr'⟩
    exact ⟨by intro h; apply hl; linarith, by intro h; apply hr; linarith,
      by intro h; apply hl'; linarith, by intro h; apply hr'; linarith⟩
  · intro M
    obtain ⟨ε, hε, he⟩ := hL.2 M
    obtain ⟨δ, hδ, hd⟩ := hR.2 M
    refine ⟨min ε δ, lt_min hε hδ, fun t ht => ?_⟩
    constructor
    · simpa only [sub_neg_eq_add, add_comm] using (min_le_left ε δ).trans (he t ht)
    · simpa only [sub_neg_eq_add, add_comm] using (min_le_right ε δ).trans (hd t ht)

#print axioms scalar_avoids_all_times
#print axioms raw_axes_avoided

end CriticalFK.F04.Boundary
