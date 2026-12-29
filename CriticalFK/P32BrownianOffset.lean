import CriticalFK.P32BrownianRecords

/-! Independent Brownian record sets with distinct deterministic origins. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32.BrownianRecords

open MoT.Pf.S01_E5

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B₁ B₂ : ℝ≥0 → Ω → ℝ}

lemma ae_not_record_at {B : ℝ≥0 → Ω → ℝ} (hb : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    {t : ℝ≥0} (ht : t ≠ 0) : ∀ᵐ ω ∂P, t ∉ recordTimes (B · ω) := by
  have h₁ : Measurable (fun ω (k : ℕ) => MoT.Pf.S01_E4.Rp B t ω) :=
    measurable_pi_iff.2 fun _ => MoT.Pf.S01_E4.measurable_Rp hc hm _
  have h₂ : Measurable (fun ω (k : ℕ) => |B t ω|) :=
    measurable_pi_iff.2 fun _ => (hm t).abs
  have hl : IdentDistrib (fun ω (k : ℕ) => MoT.Pf.S01_E4.Rp B t ω)
      (fun ω (k : ℕ) => |B t ω|) P P :=
    ⟨h₁.aemeasurable, h₂.aemeasurable, map_Rp_seq hb hm hc (fun _ => t)⟩
  have he := hl.comp (measurable_pi_apply 0)
  have hz := he.symm.ae_mem_snd (measurableSet_singleton (0 : ℝ)).compl
    ((ae_eval_ne_zero hb hm ht).mono fun ω h => by simpa using h)
  filter_upwards [hz] with ω hω hr
  apply hω
  change MoT.Pf.S01_E4.Rp B t ω = 0
  rw [← Q_false 0 B t ω]
  exact (record_iff_Q (hc ω) 0 t).1 ((mem_recordTimes (hc ω) t).1 hr)

lemma shift_first (h : BMPair B₁ B₂ P) (d : ℝ≥0) :
    BMPair (fun t ω => B₁ (d + t) ω - B₁ d ω) B₂ P where
  pre₁ := h.pre₁.shift d
  pre₂ := h.pre₂
  meas₁ t := (h.meas₁ _).sub (h.meas₁ _)
  meas₂ := h.meas₂
  cont₁ ω := ((h.cont₁ ω).comp (continuous_const.add continuous_id)).sub continuous_const
  cont₂ := h.cont₂
  indep := h.indep.comp (measurable_pi_iff.2 fun t =>
    (measurable_pi_apply (d + t)).sub (measurable_pi_apply d)) measurable_id

lemma shifted_record {x : ℝ≥0 → ℝ} (hx : Continuous x) (d u : ℝ≥0)
    (hu : d + u ∈ recordTimes x) :
    u ∈ recordTimes (fun t => x (d + t) - x d) := by
  have hc : Continuous (fun t => x (d + t) - x d) := by fun_prop
  rw [mem_recordTimes hc]
  intro v hv
  exact sub_le_sub_right ((mem_recordTimes hx _).1 hu _ (by gcongr)) _

lemma ae_offset_records (h : BMPair B₁ B₂ P) (d : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ∈ recordTimes (B₁ · ω), ∀ u ∈ recordTimes (B₂ · ω),
      t = d + u → t = 0 ∧ u = 0 := by
  have hz : ∀ᵐ ω ∂P, d = 0 ∨ d ∉ recordTimes (B₁ · ω) := by
    by_cases hd : d = 0
    · exact ae_of_all _ fun _ => Or.inl hd
    · exact (ae_not_record_at h.pre₁ h.meas₁ h.cont₁ hd).mono fun _ hh => Or.inr hh
  filter_upwards [ae_recordTimes_intersection (shift_first h d), hz]
    with ω hω hz t ht u hu htu
  have hr := shifted_record (h.cont₁ ω) d u (htu ▸ ht)
  have hu0 : u = 0 := mem_singleton_iff.1 (hω ▸ ⟨hr, hu⟩)
  have htd : t = d := by simpa [hu0] using htu
  rcases hz with hd | hd
  · exact ⟨htd.trans hd, hu0⟩
  · exact False.elim (hd (htd ▸ ht))

lemma ae_opposite_inset (h : BMPair B₁ B₂ P) {γ δ L : ℝ≥0}
    (hγ : γ ≠ 0) (hγδ : γ ≤ δ) (hδL : δ < L) :
    ∀ᵐ ω ∂P, ∀ r ∈ Icc γ δ,
      ¬ (r ∈ recordTimes (B₁ · ω) ∧ L - r ∈ recordTimes (B₂ · ω)) := by
  have := h.prob
  have : Nonempty (Icc γ δ) := ⟨⟨γ, le_rfl, hγδ⟩⟩
  let d := TopologicalSpace.denseSeq (Icc γ δ)
  have dd := TopologicalSpace.denseRange_denseSeq (Icc γ δ)
  have hsub : Continuous (fun r : Icc γ δ => L - r.1) :=
    continuous_const.sub continuous_subtype_val
  have h0 : P {ω | Hit (fun k => |B₁ (d k).1 ω|) (fun k => |B₂ (L - (d k).1) ω|)} = 0 := by
    refine measure_mono_null (fun ω hω => ?_)
      (ae_iff.1 (ae_not_both_zero_reversed h hγ hγδ hδL))
    obtain ⟨x, h1, h2⟩ := (hit_iff (α := Icc γ δ)
      (F := fun r => |B₁ r.1 ω|) (G := fun r => |B₂ (L - r.1) ω|)
      ((h.cont₁ ω).comp continuous_subtype_val).abs ((h.cont₂ ω).comp hsub).abs dd).1 hω
    exact fun hall => hall x.1 x.2 ⟨abs_eq_zero.1 h1, abs_eq_zero.1 h2⟩
  rw [← prob_hit_Rp h (fun k => (d k).1) (fun k => L - (d k).1)] at h0
  have ha : ∀ᵐ ω ∂P, ¬ Hit (fun k => MoT.Pf.S01_E4.Rp B₁ (d k).1 ω)
      (fun k => MoT.Pf.S01_E4.Rp B₂ (L - (d k).1) ω) := by
    simpa only [ae_iff, not_not] using h0
  filter_upwards [ha] with ω hω r hr hh
  apply hω
  apply (hit_iff (α := Icc γ δ) (F := fun r => MoT.Pf.S01_E4.Rp B₁ r.1 ω)
    (G := fun r => MoT.Pf.S01_E4.Rp B₂ (L - r.1) ω)
    ((continuous_Rp (h.cont₁ ω)).comp continuous_subtype_val)
    ((continuous_Rp (h.cont₂ ω)).comp hsub) dd).2
  exact ⟨⟨r, hr⟩,
    (Q_false L B₁ r ω) ▸ (record_iff_Q (h.cont₁ ω) L r).1
      ((mem_recordTimes (h.cont₁ ω) r).1 hh.1),
    (Q_false L B₂ (L - r) ω) ▸ (record_iff_Q (h.cont₂ ω) L _).1
      ((mem_recordTimes (h.cont₂ ω) _).1 hh.2)⟩

lemma ae_opposite_records (h : BMPair B₁ B₂ P) (L : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ∈ recordTimes (B₁ · ω), ∀ u ∈ recordTimes (B₂ · ω),
      t + u = L → t = 0 ∧ u = 0 := by
  by_cases hL : L = 0
  · subst L
    exact ae_of_all _ fun _ t _ u _ he => add_eq_zero.1 he
  have ha : ∀ᵐ ω ∂P, ∀ n m : ℕ, ∀ r ∈ Icc ((n + 1 : ℝ≥0)⁻¹) (L - (m + 1 : ℝ≥0)⁻¹),
      ¬ (r ∈ recordTimes (B₁ · ω) ∧ L - r ∈ recordTimes (B₂ · ω)) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    by_cases hnm : (n + 1 : ℝ≥0)⁻¹ ≤ L - (m + 1 : ℝ≥0)⁻¹
    · exact ae_opposite_inset h (by positivity) hnm
        (tsub_lt_self (pos_iff_ne_zero.2 hL) (by positivity))
    · exact ae_of_all _ fun _ r hr => False.elim (hnm (hr.1.trans hr.2))
  filter_upwards [ha, ae_not_record_at h.pre₁ h.meas₁ h.cont₁ hL,
    ae_not_record_at h.pre₂ h.meas₂ h.cont₂ hL] with ω hω hn₁ hn₂ t ht u hu he
  have ht0 : 0 < t := by
    by_contra hh
    have ht0 : t = 0 := le_antisymm (le_of_not_gt hh) zero_le
    have : u = L := by simpa [ht0] using he
    exact hn₂ (this ▸ hu)
  have hu0 : 0 < u := by
    by_contra hh
    have hu0 : u = 0 := le_antisymm (le_of_not_gt hh) zero_le
    have : t = L := by simpa [hu0] using he
    exact hn₁ (this ▸ ht)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hu0
  have hmt : t ≤ L - (m + 1 : ℝ≥0)⁻¹ := by
    apply le_tsub_of_add_le_right
    rw [← he]
    have hh : (m + 1 : ℝ≥0)⁻¹ ≤ u := by simpa only [one_div] using hm.le
    gcongr
  exact False.elim (hω n m t ⟨by simpa only [one_div] using hn.le, hmt⟩
    ⟨ht, by simpa [← he] using hu⟩)

#print axioms ae_offset_records
#print axioms ae_opposite_records

end CriticalFK.P32.BrownianRecords
