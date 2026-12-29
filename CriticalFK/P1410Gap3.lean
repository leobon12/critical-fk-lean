import CriticalFK.P522Plan

/-! Proof of `P522.Gap3`: choice of continuity values for the four scalar
thresholds of a safe witness under a fixed probability law. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1410

/-- Only countably many positive real levels carry mass. -/
theorem countable_levels {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {g : Ω → ℝ≥0∞} (hg : AEMeasurable g μ) :
    {r : ℝ | 0 < r ∧ 0 < μ {ω | g ω = ENNReal.ofReal r}}.Countable := by
  have h := Measure.countable_meas_level_set_pos₀ hg.nullMeasurable
  refine MapsTo.countable_of_injOn (f := ENNReal.ofReal) (fun r hr => hr.2) ?_ h
  intro r hr s hs hrs
  exact (ENNReal.ofReal_eq_ofReal_iff hr.1.le hs.1.le).1 hrs

/-- A tie `F = r * L` is a level of the ratio `F / L` when `L` is positive and finite. -/
theorem tie_null {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F L : Ω → ℝ≥0∞} (hL : ∀ᵐ ω ∂μ, 0 < L ω ∧ L ω < ∞) {c : ℝ≥0∞}
    (h : μ {ω | F ω / L ω = c} = 0) : μ {ω | F ω = c * L ω} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem] at h ⊢
  filter_upwards [hL, h] with ω hω hn he
  apply hn
  rw [show F ω = c * L ω from he, ENNReal.mul_div_cancel_right hω.1.ne' hω.2.ne]

/-- A positive real outside the exceptional set is a null level. -/
theorem null_of_notMem {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (h : r ∉ {r : ℝ | 0 < r ∧ 0 < μ {ω | g ω = ENNReal.ofReal r}}) :
    μ {ω | g ω = ENNReal.ofReal r} = 0 := by
  by_contra hne
  exact h ⟨hr, pos_iff_ne_zero.2 hne⟩

/-- Shrink an interval to good endpoints, keeping positive mass. -/
theorem shrink {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {L : Ω → ℝ≥0∞}
    {S : Set Ω} (hS : 0 < μ S) {A A₁ : ℝ} (hA : 0 < A)
    (hlow : ∀ ω ∈ S, ENNReal.ofReal A < L ω) (hupp : ∀ ω ∈ S, L ω < ENNReal.ofReal A₁)
    {B : Set ℝ} (hB : B.Countable) :
    ∃ a b : ℝ, a ∉ B ∧ b ∉ B ∧ A < a ∧ a < b ∧ b < A₁ ∧
      0 < μ (S ∩ {ω | ENNReal.ofReal a < L ω ∧ L ω < ENNReal.ofReal b}) := by
  obtain ⟨T, hTB, hT, hTd⟩ := (hB.dense_compl ℝ).exists_countable_dense_subset
  by_contra hc
  push Not at hc
  apply hS.ne'
  have hsub : S ⊆ ⋃ a ∈ T, ⋃ b ∈ T, ⋃ (_ : A < a ∧ a < b ∧ b < A₁),
      S ∩ {ω | ENNReal.ofReal a < L ω ∧ L ω < ENNReal.ofReal b} := by
    intro ω hω
    have h1 := hlow ω hω
    have h2 := hupp ω hω
    have hfin : L ω ≠ ∞ := (h2.trans ENNReal.ofReal_lt_top).ne
    have h1' : A < (L ω).toReal := (ENNReal.ofReal_lt_iff_lt_toReal hA.le hfin).1 h1
    have h2' : (L ω).toReal < A₁ := (ENNReal.lt_ofReal_iff_toReal_lt hfin).1 h2
    obtain ⟨a, haT, ha1, ha2⟩ := hTd.exists_between h1'
    obtain ⟨b, hbT, hb1, hb2⟩ := hTd.exists_between h2'
    simp only [mem_iUnion]
    exact ⟨a, haT, b, hbT, ⟨ha1, ha2.trans hb1, hb2⟩, hω,
      (ENNReal.ofReal_lt_iff_lt_toReal (hA.trans ha1).le hfin).2 ha2,
      (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hb1⟩
  refine measure_mono_null hsub ?_
  refine (measure_biUnion_null_iff hT).2 fun a ha => ?_
  refine (measure_biUnion_null_iff hT).2 fun b hb => ?_
  refine measure_iUnion_null fun h => ?_
  exact le_antisymm (hc a b (hTB ha) (hTB hb) h.1 h.2.1 h.2.2) bot_le

theorem Gap3_of : CriticalFK.P522.Gap3 := by
  intro Ω _ O W μ hμ E d v C η η₀ hv hr hη hηη₀ hη₀C hpos
  obtain ⟨hU, hW, hcU, hUW, hK, hKU, hp₀, hp₁, hne, hA, hAA₁, hA₁, hs₀⟩ := hv
  have hLm := hr.1
  have hL := hr.2.2.2.2
  -- the thresholds of the two exits and of the budget
  obtain ⟨s, hsB, hs1, hs2⟩ :=
    (((countable_levels (hr.2.1.div hLm)).union
      (countable_levels (hr.2.2.1.div hLm))).dense_compl ℝ).exists_between hs₀
  obtain ⟨t, htB, ht1, ht2⟩ :=
    ((countable_levels (hr.2.2.2.1.div hLm)).dense_compl ℝ).exists_between
      (show C - η₀ < C - η by linarith)
  have hs0 : 0 < s := one_pos.trans hs1
  have ht0 : 0 < t := by linarith
  -- the length interval
  obtain ⟨a, b, haB, hbB, hAa, hab, hbA, hmass⟩ :=
    shrink (L := fun ω => v.length (d ω)) hpos hA (fun ω hω => hω.1) (fun ω hω => hω.2.1)
      (countable_levels hLm)
  have ha0 : 0 < a := hA.trans hAa
  have hCt : C - (C - t) = t := by ring
  let v' : S18.Witness O := {v with A := a, A₁ := b, s₀ := s}
  have hr' : P522.WitnessReaders μ E d v' := hr
  refine ⟨C - t, a, b, s, by linarith, by linarith,
    ⟨hU, hW, hcU, hUW, hK, hKU, hp₀, hp₁, hne, ha0, hab, by linarith, hs1⟩,
    hr'.event_null C (C - t), ?_, null_of_notMem ha0 haB,
    null_of_notMem (ha0.trans hab) hbB, ?_, ?_⟩
  · refine hmass.trans_le (measure_mono ?_)
    rintro ω ⟨⟨-, -, h3, h4, h5⟩, h6, h7⟩
    refine ⟨h6, h7, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (mul_le_mul_left (ENNReal.ofReal_le_ofReal hs2.le) _) h3
    · exact lt_of_le_of_lt (mul_le_mul_left (ENNReal.ofReal_le_ofReal hs2.le) _) h4
    · rw [hCt]
      exact lt_of_le_of_lt (mul_le_mul_left (ENNReal.ofReal_le_ofReal ht2.le) _) h5
  · intro p hp
    rcases hp with rfl | hp
    · exact tie_null hL (null_of_notMem hs0 fun h => hsB (Or.inl h))
    · rw [mem_singleton_iff.1 hp]
      exact tie_null hL (null_of_notMem hs0 fun h => hsB (Or.inr h))
  · rw [hCt]
    exact tie_null hL (null_of_notMem ht0 htB)

end CriticalFK.P1410
