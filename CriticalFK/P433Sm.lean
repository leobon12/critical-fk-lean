import CriticalFK.P433Bead
import CriticalFK.P98Weights

/-! P433, part S: small in probability; uniform tails of the beads; the place of the maximum goes to infinity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For
open CriticalFK.S04 (StripNoise)
open CriticalFK.P283 (hl st arM leM)
open CriticalFK.P98 (far)
open scoped ENNReal NNReal
namespace CriticalFK.P433

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Convergence to zero in probability. -/
def Sm (P : Measure Ω) (f : ℕ → Ω → ℝ≥0∞) : Prop := ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => P {ω | ε ≤ f n ω}) atTop (𝓝 0)

theorem Sm.add {f g : ℕ → Ω → ℝ≥0∞} (hf : Sm P f) (hg : Sm P g) : Sm P fun n ω => f n ω + g n ω := fun ε hε => by
  have h2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h := (hf _ h2).add (hg _ h2)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hc
  simp only [mem_union, mem_setOf_eq, not_or, not_le] at hc
  exact absurd (show ε ≤ f n ω + g n ω from hω) (not_le.2 ((ENNReal.add_lt_add hc.1 hc.2).trans_le (ENNReal.add_halves ε).le))

theorem Sm.mono {f g : ℕ → Ω → ℝ≥0∞} (hf : Sm P f) (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, g n ω ≤ f n ω) : Sm P g := fun ε hε => by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hf ε hε) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  exact measure_mono_ae (hn.mono fun ω h1 (h2 : ε ≤ _) => h2.trans h1)

theorem sm_ae [IsFiniteMeasure P] {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (h : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0)) : Sm P f := fun ε hε => by
  have h1 := tendsto_lintegral_of_dominated_convergence (μ := P) (F := fun n ω => {ω | ε ≤ f n ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω) (f := fun _ => 0) (fun _ => 1)
    (fun n => measurable_const.indicator (measurableSet_le measurable_const (hf n))) (fun n => ae_of_all _ fun ω => indicator_le_self _ (fun _ => (1 : ℝ≥0∞)) ω)
    (by simp) (h.mono fun ω hω => ?_)
  · simpa only [lintegral_indicator_const (measurableSet_le measurable_const (hf _)), one_mul, lintegral_zero] using h1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (gt_mem_nhds hε)] with n hn
    have h2 : ω ∉ {ω | ε ≤ f n ω} := not_le.2 hn
    exact (indicator_of_notMem h2 (fun _ => (1 : ℝ≥0∞))).symm

theorem markov {f : Ω → ℝ≥0∞} (hf : Measurable f) {q : ℝ} (hq : 0 < q) {ε : ℝ≥0∞} (hε : 0 < ε) (ht : ε ≠ ⊤) : P {ω | ε ≤ f ω} ≤ (ε ^ q)⁻¹ * ∫⁻ ω, f ω ^ q ∂P := by
  have h0 : ε ^ q ≠ 0 := by simp [hε.ne', ht, hq.le]
  have h1 : ε ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le ht
  have h := mul_meas_ge_le_lintegral (μ := P) (hf.pow_const q) (ε ^ q)
  have e : {ω | ε ^ q ≤ f ω ^ q} = {ω | ε ≤ f ω} := by ext ω; exact ENNReal.rpow_le_rpow_iff hq
  rw [e] at h
  calc _ = (ε ^ q)⁻¹ * (ε ^ q * P {ω | ε ≤ f ω}) := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 h1, one_mul]
    _ ≤ _ := by gcongr

theorem sm_mom {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) {q : ℝ} (hq : 0 < q) {C : ℕ → ℝ≥0∞} (hC : Tendsto C atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∫⁻ ω, f n ω ^ q ∂P ≤ C n) : Sm P f := fun ε hε => by
  wlog ht : ε ≠ ⊤ generalizing ε
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (this 1 one_pos ENNReal.one_ne_top) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    exact le_trans (by rw [not_not.1 ht]; exact le_top) (show ε ≤ f n ω from hω)
  have h1 : Tendsto (fun n => (ε ^ q)⁻¹ * C n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hC (Or.inr (ENNReal.inv_ne_top.2 (by simp [hε.ne', ht, hq.le])))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  exact (markov (hf n) hq hε ht).trans (by gcongr)

/-- A subsequence which converges almost surely. -/
theorem Sm.sub {f : ℕ → Ω → ℝ≥0∞} (hf : Sm P f) : ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun j => f (ns j) ω) atTop (𝓝 0) := by
  have h1 : TendstoInMeasure P (fun n ω => (min (f n ω) 1).toReal) atTop fun _ => (0 : ℝ) := tendstoInMeasure_iff_dist.2 fun ε hε => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)) (fun _ => zero_le) fun n =>
      measure_mono fun ω (hω : ε ≤ dist (min (f n ω) 1).toReal 0) => ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hω
    exact (ENNReal.ofReal_le_of_le_toReal hω).trans (min_le_left _ _)
  obtain ⟨ns, h2, h3⟩ := h1.exists_seq_tendsto_ae
  refine ⟨ns, h2, h3.mono fun ω h => ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_⟩
  have h4 := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h4
  filter_upwards [h4.eventually (gt_mem_nhds (lt_min hε one_pos))] with j hj
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))] at hj
  by_contra hc
  exact absurd hj (not_lt.2 (min_le_min_right _ (not_le.1 hc).le))

theorem Sm.comp {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {f : ℕ → Ω → ℝ≥0∞} (hf : Sm P f) {t : ℕ → Ω' → Ω}
    (ht : ∀ n, MeasurePreserving (t n) P' P) : Sm P' fun n ω => f n (t n ω) := fun ε hε => by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf ε hε) (fun _ => zero_le) fun n => ?_
  have h := Measure.le_map_apply (μ := P') (ht n).measurable.aemeasurable {ω | ε ≤ f n ω}
  rwa [(ht n).map_eq] at h

/-- Tails beyond a random radius. -/
theorem sm_tail {f u : ℕ → Ω → ℝ≥0∞} (hu : Sm P u) {F : ℕ → ℝ → Ω → ℝ≥0∞} (mF : ∀ n K, Measurable (F n K)) {q : ℝ} (hq : 0 < q)
    (hF : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K, ∀ᶠ n in atTop, ∫⁻ ω, F n K ω ^ q ∂P ≤ δ) (h : ∀ K : ℝ, ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ∀ n ω, u n ω < ρ → f n ω ≤ F n K ω) : Sm P f := fun ε hε => by
  wlog ht : ε ≠ ⊤ generalizing ε
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (this 1 one_pos ENNReal.one_ne_top) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    exact le_trans (by rw [not_not.1 ht]; exact le_top) (show ε ≤ f n ω from hω)
  have h0 : ε ^ q ≠ 0 := by simp [hε.ne', ht, hq.le]
  have h1 : ε ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le ht
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨K, hK⟩ := hF (ε ^ q * (δ / 2)) (ENNReal.mul_pos h0 (ENNReal.half_pos hδ.ne').ne')
  obtain ⟨ρ, hρ, h2⟩ := h K
  filter_upwards [hK, (hu ρ hρ).eventually (gt_mem_nhds (ENNReal.half_pos hδ.ne'))] with n h3 h4
  calc P {ω | ε ≤ f n ω} ≤ P ({ω | ρ ≤ u n ω} ∪ {ω | ε ≤ F n K ω}) := measure_mono fun ω hω => by
        by_cases h5 : ρ ≤ u n ω
        · exact Or.inl h5
        · exact Or.inr (le_trans hω (h2 n ω (not_le.1 h5)))
    _ ≤ δ / 2 + (ε ^ q)⁻¹ * (ε ^ q * (δ / 2)) := (measure_union_le _ _).trans (add_le_add h4.le ((markov (mF n K) hq hε ht).trans (mul_le_mul_right h3 _)))
    _ = δ := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 h1, one_mul, ENNReal.add_halves]

end

/-- **Uniform tails.** -/
theorem hl_tail : ∃ q₁ q₂ g : ℝ, 0 < q₁ ∧ 0 < q₂ ∧ g ∈ Ico (1 : ℝ) 2 ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℝ, ∀ η ∈ Ioo g 2, ∀ c ∈ Icc (0 : ℝ) 1,
    ∫⁻ ω, ln η (hl c η ω) (far ℝ K) ^ q₁ ∂S04.stripNoiseLaw ≤ ε ∧ ∫⁻ ω, ar η (hl c η ω) (far ℂ K) ^ q₂ ∂S04.stripNoiseLaw ≤ ε := by
  obtain ⟨B, g, hg, hB⟩ := scale_bd
  obtain ⟨q₂, g₁, hq₂, hg₁, -, a1⟩ := P283.ar_moments P97.U4_2_whitney_of 1
  obtain ⟨g₂, hg₂, C₂, hC₂, hb⟩ := P283.latB_band P149.local_chaos
  have h34 : (0 : ℝ) < 3 / 4 := by norm_num
  have b1 := (P283.le_moments h34 (by norm_num) hg₂ hC₂ hb 1).2
  refine ⟨3 / 4, q₂, max g (max g₁ g₂), h34, hq₂, ⟨hg.1.trans (le_max_left _ _), max_lt hg.2 (max_lt hg₁.2 hg₂.2)⟩, fun ε hε => ?_⟩
  have hBt : ENNReal.ofReal (max B 1) ^ (3 / 4 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg h34.le ENNReal.ofReal_ne_top
  have hB0 : ENNReal.ofReal (max B 1) ^ (3 / 4 : ℝ) ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (lt_max_of_lt_right one_pos)) ENNReal.ofReal_ne_top).ne'
  obtain ⟨K₁, hK₁⟩ := a1 ε hε
  obtain ⟨K₂, hK₂⟩ := b1 (ε / ENNReal.ofReal (max B 1) ^ (3 / 4 : ℝ)) (ENNReal.div_pos hε.ne' hBt)
  have mono : ∀ {E : Type} [Norm E] {K K' : ℝ}, K ≤ K' → far E K' ⊆ far E K := fun h x hx => lt_of_le_of_lt h hx
  refine ⟨max K₁ K₂, fun η hη c hc => ⟨?_, ?_⟩⟩
  · have e1 : ∀ ω, ln η (hl c η ω) (far ℝ (max K₁ K₂)) ^ (3 / 4 : ℝ) ≤ ENNReal.ofReal (max B 1) ^ (3 / 4 : ℝ) * leM η c ω (far ℝ K₂) ^ (3 / 4 : ℝ) := fun ω => by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ h34.le]
      refine ENNReal.rpow_le_rpow ?_ h34.le
      show ENNReal.ofReal (S04.boundaryScale η) * leM η c ω _ ≤ _
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((hB η ⟨(le_max_left _ _).trans_lt hη.1, hη.2⟩).trans (le_max_left _ _))) (measure_mono (mono (le_max_right _ _)))
    refine (lintegral_mono e1).trans ?_
    rw [lintegral_const_mul' _ _ hBt]
    refine (mul_le_mul_right (hK₂ η ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt hη.1, hη.2⟩ c hc) _).trans ?_
    rw [ENNReal.mul_div_cancel hB0 hBt]
  · refine le_trans (lintegral_mono_ae ?_) (hK₁ η ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt hη.1, hη.2⟩ c hc)
    filter_upwards [P283.hl_chart] with ω h
    refine ENNReal.rpow_le_rpow ?_ hq₂.le
    rw [ar, Measure.map_apply Complex.measurable_exp (P98.measurableSet_far ℂ _), h c η]
    exact measure_mono (preimage_mono (mono (le_max_left _ _)))

/-- **The maximum moves to infinity.** -/
theorem max_far {b : TwoSided} (hb : ∀ d, Continuous (hat 2 d b)) {d L : ℕ → ℝ} (hd : ∀ n, d n ∈ Icc (0 : ℝ) 1) (hL : ∀ᶠ n in atTop, 0 < L n)
    (h : Tendsto (fun n => hat 2 (d n) b (L n)) atTop atBot) : Tendsto L atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := K)).bddBelow_image (hb 0).continuousOn
  filter_upwards [hL, h.eventually_lt_atBot (B - K)] with n h1 h2
  by_contra hc
  have h3 : L n ∈ Icc 0 K := ⟨h1.le, (not_le.1 hc).le⟩
  have h4 : B ≤ hat 2 0 b (L n) := hB ⟨_, h3, rfl⟩
  have h5 := (abs_le.1 (P283.hat_lip2 (d n) 0 b (L n))).1
  rw [sub_zero, abs_of_nonneg (hd n).1, abs_of_pos h1] at h5
  nlinarith [(hd n).2, h3.2]

end CriticalFK.P433
