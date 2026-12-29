import CriticalFK.P143Levels
import CriticalFK.P143Dips

/-! # P143, part 13. No two times of a Cauchy path are linked -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP}

/-- The path before `q`, read backwards from `q`, and frozen after time `q`. -/
def frozen (q : ℝ≥0) (w : SP) : SP :=
  ⟨fun u => if u < q then Function.leftLim w.val (q - u) - w.val q else w.val 0 - w.val q, by
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rcases lt_or_ge a q with h | h
      · have h1 := (back q w).property.isRightContinuous a
        rw [ContinuousWithinAt, back_val h] at h1
        rw [ContinuousWithinAt, if_pos h]
        apply h1.congr'
        filter_upwards [Ioo_mem_nhdsGT h] with s hs
        rw [if_pos hs.2, back_val hs.2]
      · rw [ContinuousWithinAt, if_neg (not_lt.2 h)]
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (if_neg (not_lt.2 (h.trans (le_of_lt hs)))).symm
    · rcases le_or_gt a q with h | h
      · obtain ⟨l, hl⟩ := (back q w).property.tendsto_nhdsLT a
        refine ⟨l, hl.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s < q := lt_of_lt_of_le hs h
        rw [if_pos hs', back_val hs']
      · refine ⟨w.val 0 - w.val q, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT h] with s hs
        exact (if_neg (not_lt.2 hs.1.le)).symm⟩

lemma frozen_lt {q u : ℝ≥0} (h : u < q) (w : SP) : (frozen q w).val u = (back q w).val u := by
  rw [back_val h]; exact if_pos h

lemma past_leftLim (hμ : IsC μ) {t q : ℝ≥0} (h : t ≤ q) :
    Measurable[past μ q] (fun w : SP => Function.leftLim w.val t) := by
  rcases eq_or_lt_of_le (zero_le (a := t)) with h0 | h0
  · subst h0
    simp only [leftLim_zero]
    exact past_eval hμ h
  · refine @measurable_of_tendsto_metrizable _ _ (past μ q) _ _ _ _
      (fun (n : ℕ) (w : SP) => w.val (t - 1 / ((n : ℝ≥0) + 1))) _
      (fun n => past_eval hμ (tsub_le_self.trans h)) (tendsto_pi_nhds.2 fun w => ?_)
    refine (w.property.tendsto_nhdsLT_leftLim t).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · simpa using (tendsto_const_nhds (x := t)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    · exact .of_forall fun n => tsub_lt_self h0 (by positivity)

lemma past_frozen (hμ : IsC μ) (q : ℝ≥0) : Measurable[past μ q] (frozen q) := by
  have h1 : @Measurable SP (ℝ≥0 → ℝ) (past μ q) _ (fun w => (frozen q w).val) := by
    refine (@measurable_pi_iff SP ℝ≥0 (fun _ => ℝ) (past μ q) _ _).2 fun u => ?_
    by_cases h : u < q
    · have e : (fun w : SP => (frozen q w).val u) =
          fun w => Function.leftLim w.val (q - u) - w.val q := funext fun w => if_pos h
      rw [e]
      exact (past_leftLim hμ tsub_le_self).sub (past_eval hμ le_rfl)
    · have e : (fun w : SP => (frozen q w).val u) = fun w => w.val 0 - w.val q :=
        funext fun w => if_neg h
      rw [e]
      exact (past_eval hμ zero_le).sub (past_eval hμ le_rfl)
  rintro _ ⟨B, hB, rfl⟩
  exact h1 hB

lemma hitB_frozen {q : ℝ≥0} {x ε : ℝ} (w : SP) : frozen q w ∈ HitB q x ε ↔ back q w ∈ HitB q x ε := by
  constructor
  · rintro ⟨s, hs, c, hc, h1, h2⟩
    exact ⟨s, hs, c, hc, by rwa [← frozen_lt hs], fun r hr => by
      rw [← frozen_lt (hr.trans_lt hs)]; exact h2 r hr⟩
  · rintro ⟨s, hs, c, hc, h1, h2⟩
    exact ⟨s, hs, c, hc, by rwa [frozen_lt hs], fun r hr => by
      rw [frozen_lt (hr.trans_lt hs)]; exact h2 r hr⟩

/-- The law of the two sides of `q`: the backward side is only seen before time `q`. -/
lemma two_sides (hμ : IsC μ) (q : ℝ≥0) {ι : Type*} (I : Finset ι) (x ε : ι → ℝ) (I' : ℕ → Finset ι)
    (x' ε' : ℕ → ι → ℝ) (hz : (μ.prod μ) (⋂ n : ℕ, ⋃ k ∈ I' n,
      Hit (x' n k) (ε' n k) ×ˢ Hit (x' n k) (ε' n k)) = 0) :
    ∀ᵐ w ∂μ, ∃ n : ℕ, ∀ k ∈ I' n,
      ¬ (back q w ∈ HitB q (x' n k) (ε' n k) ∧ shift q w ∈ Hit (x' n k) (ε' n k)) := by
  have := hμ.prob
  have hfm : Measurable (frozen q) := (past_frozen hμ q).mono ((past μ).le q) le_rfl
  have hi := indep_past_shift hμ (past_frozen hμ q) measurable_id
  let A : Set (SP × SP) := ⋂ n : ℕ, ⋃ k ∈ I' n,
    HitB q (x' n k) (ε' n k) ×ˢ Hit (x' n k) (ε' n k)
  have hA : MeasurableSet A := MeasurableSet.iInter fun n =>
    Finset.measurableSet_biUnion _ fun k _ => (measurable_hitB hμ _ _ _).prod (measurable_Hit hμ _ _)
  have hl := (indepFun_iff_map_prod_eq_prod_map_map hfm.aemeasurable
    (measurable_shift q).aemeasurable).1 hi
  -- the backward side has the law of the frozen back path
  have hb : ∀ B : SP → Prop, True := fun _ => trivial
  have h0 : ((μ.map (frozen q)).prod μ) A = 0 := by
    rw [Measure.measure_prod_null hA]
    have hz' := (Measure.measure_prod_null (MeasurableSet.iInter fun n =>
      Finset.measurableSet_biUnion (I' n) fun k _ =>
        (measurable_Hit hμ (x' n k) (ε' n k)).prod (measurable_Hit hμ (x' n k) (ε' n k)))).1 hz
    have hz2 := (back_preserving hμ q).quasiMeasurePreserving.ae hz'
    refine (ae_map_iff hfm.aemeasurable (measurableSet_eq_fun
      (measurable_measure_prodMk_left hA) measurable_const)).2 ?_
    filter_upwards [hz2] with w hw
    refine measure_mono_null ?_ hw
    intro v hv
    simp only [A, mem_preimage, mem_iInter, mem_iUnion, mem_prod, exists_prop] at hv ⊢
    intro n
    obtain ⟨k, hk, h1, h2⟩ := hv n
    exact ⟨k, hk, hitB_sub _ _ _ ((hitB_frozen w).1 h1), h2⟩
  have hs : μ.map (shift q) = μ := (shift_preserving hμ q).map_eq
  have h1 : μ ((fun w => (frozen q w, shift q w)) ⁻¹' A) = 0 := by
    rw [← Measure.map_apply (hfm.prodMk (measurable_shift q)) hA, hl, hs]
    exact h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with w hw
  by_contra hcon
  push Not at hcon
  apply hw
  simp only [A, mem_preimage, mem_iInter, mem_iUnion, mem_prod, exists_prop]
  intro n
  obtain ⟨k, hk, h2, h3⟩ := hcon n
  exact ⟨k, hk, (hitB_frozen w).2 h2, h3⟩

/-- For a fixed split `q` there is no link across `q`. -/
lemma no_link_across (hμ : IsC μ) (q : ℝ≥0) : ∀ᵐ w ∂μ, ∀ g > 0, ∀ T,
    ¬ (Lev (back q w) q g ∧ Lev (shift q w) T g) := by
  have h : ∀ j : ℤ, ∀ᵐ w ∂μ, ∃ n : ℕ, ∀ k ∈ Finset.Ico (2 * (n + 1)) (2 * (n + 1) + 2 * (n + 1)),
      ¬ (back q w ∈ HitB q (k * ((2 : ℝ) ^ j / (2 * (n + 1 : ℕ)))) (2 * ((2 : ℝ) ^ j / (2 * (n + 1 : ℕ)))) ∧
        shift q w ∈ Hit (k * ((2 : ℝ) ^ j / (2 * (n + 1 : ℕ)))) (2 * ((2 : ℝ) ^ j / (2 * (n + 1 : ℕ))))) := by
    intro j
    have hz := common_levels_null hμ (show (0 : ℝ) < 2 ^ j by positivity)
    refine two_sides hμ q (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0)
      (fun n => Finset.Ico (2 * (n + 1)) (2 * (n + 1) + 2 * (n + 1)))
      (fun n k => k * ((2 : ℝ) ^ j / (2 * (n + 1 : ℕ)))) (fun n k => 2 * ((2 : ℝ) ^ j / (2 * (n + 1 : ℕ)))) ?_
    refine measure_mono_null ?_ hz
    intro p hp
    simp only [mem_iInter] at hp ⊢
    intro n hn
    have := hp (n - 1)
    rwa [Nat.sub_add_cancel hn] at this
  filter_upwards [ae_all_iff.2 h] with w hw g hg T hc
  obtain ⟨j, hj1, hj2⟩ := exists_mem_Ioc_zpow hg (one_lt_two (α := ℝ))
  obtain ⟨n, hn⟩ := hw j
  have hj2' : g ≤ 2 * (2 : ℝ) ^ j := by rwa [zpow_add_one₀ (by norm_num), mul_comm] at hj2
  obtain ⟨k, hk, h1, h2⟩ := lev_cell (show (0 : ℝ) < 2 ^ j by positivity) hj1 hj2'
    (show 1 ≤ n + 1 by omega)
  exact hn k hk ⟨lev_hit hc.1 h1 h2, hitB_sub _ _ _ (lev_hit hc.2 h1 h2)⟩

/-- **No two distinct times are linked.** -/
theorem no_link (hμ : IsC μ) : ∀ᵐ w ∂μ, ∀ s t h, s < t → Val w.val s h → Val w.val t h →
    (∀ r ∈ Ioo s t, h ≤ w.val r) → False := by
  have h1 : ∀ᵐ w ∂μ, ∀ i : ℕ, ∀ g > 0, ∀ T,
      ¬ (Lev (back (TopologicalSpace.denseSeq ℝ≥0 i) w) (TopologicalSpace.denseSeq ℝ≥0 i) g ∧
        Lev (shift (TopologicalSpace.denseSeq ℝ≥0 i) w) T g) :=
    ae_all_iff.2 fun i => no_link_across hμ _
  have h2 : ∀ᵐ w ∂μ, ∀ i : ℕ, ¬ FwdAt w.val (TopologicalSpace.denseSeq ℝ≥0 i)
      (w.val (TopologicalSpace.denseSeq ℝ≥0 i)) := ae_all_iff.2 fun i => dip_fwd hμ _
  filter_upwards [h1, h2, dip_zero hμ] with w h1 h2 h3 s t h hst hs ht hr
  rcases eq_or_lt_of_le (zero_le (a := s)) with h0 | h0
  · subst h0
    apply h3
    have : w.val 0 = h := by
      rcases hs with hs | hs
      · exact hs
      · rwa [leftLim_zero] at hs
    rw [this]
    exact ⟨t, hst, hr⟩
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr hst)
  set q := TopologicalSpace.denseSeq ℝ≥0 i with hq
  have hlt : h < w.val q := by
    refine lt_of_le_of_ne (hr q hi) fun he => h2 i ?_
    rw [← hq, ← he]
    exact ⟨t, hi.2, fun r hr' => hr r ⟨hi.1.trans hr'.1, hr'.2⟩⟩
  refine h1 i (w.val q - h) (by linarith) (t - q + 1) ⟨⟨q - s, tsub_lt_self (h0.trans hi.1) h0,
    tsub_pos_of_lt hi.1, ?_, ?_⟩, t - q, lt_add_of_pos_right _ one_pos, tsub_pos_of_lt hi.2, ?_, ?_⟩
  · have := back_Val h0 hi.1 w hs
    rwa [neg_sub]
  · intro r hr'
    rw [neg_sub]
    have h4 := back_ge le_rfl w (s := s) (a := h) fun r hr' => hr r ⟨hr'.1, hr'.2.trans hi.2⟩
    rcases eq_or_lt_of_le (zero_le (a := r)) with h5 | h5
    · subst h5
      rw [back_val (h0.trans hi.1), tsub_zero]
      have := le_leftLim_of w.property hi.1 fun r hr' => hr r ⟨hr'.1, hr'.2.trans hi.2⟩
      linarith
    · exact h4 r ⟨by rwa [tsub_self], hr'⟩
  · rw [neg_sub]
    have hqt : q + (t - q) = t := add_tsub_cancel_of_le hi.2.le
    rcases ht with ht | ht
    · left; rw [shift_val, hqt, ht]
    · right
      have := leftNeBot (tsub_pos_of_lt hi.2)
      apply tendsto_nhds_unique ((shift q w).property.tendsto_nhdsLT_leftLim (t - q))
      have h5 : Tendsto (fun u => q + u) (𝓝[<] (t - q)) (𝓝[<] t) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h7 : Continuous fun u : ℝ≥0 => q + u := by fun_prop
          have h8 := h7.tendsto (t - q)
          rw [hqt] at h8
          exact h8.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu
          exact lt_tsub_iff_left.1 (show u < t - q from hu)
      have h6 := ((w.property.tendsto_nhdsLT_leftLim t).comp h5).sub_const (w.val q)
      rwa [ht] at h6
  · intro r hr'
    rw [neg_sub, shift_val]
    rcases eq_or_lt_of_le (zero_le (a := r)) with h5 | h5
    · subst h5; rw [add_zero]; linarith
    · have := hr (q + r) ⟨hi.1.trans (lt_add_of_pos_right _ h5), lt_tsub_iff_left.1 hr'⟩
      linarith

end CriticalFK.P143
