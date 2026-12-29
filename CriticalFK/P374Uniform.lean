import CriticalFK.S17StatementsUniform
import CriticalFK.S17StatementsShortcuts
import CriticalFK.P343

/-! P374: U9.uniform (both parts, p. 159) and U9.shift (pp. 160–161), without hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P374

theorem U9_uniform_atoms_of : CriticalFK.S17.U9_uniform_atoms := by
  intro Ω Y _ _ μ c hμ hc hv bad hbad η hη _
  obtain ⟨M, δ, h0, h1, hM⟩ := P343.exists_truncation μ hc hv hη
  refine ⟨M, δ, h0, h1.trans_lt ENNReal.one_lt_top, hM.le, fun i => ?_⟩
  have hB := P343.measurableSet_truncationBad hc M h1
  have hδt : δ ≠ ∞ := (h1.trans_lt ENNReal.one_lt_top).ne
  have hS : MeasurableSet {ω | ∃ a < c.count ω, bad i ω (c.value ω a)} := by
    have : {ω | ∃ a < c.count ω, bad i ω (c.value ω a)} =
        ⋃ a, ({ω | a < c.count ω} ∩ {ω | bad i ω (c.value ω a)}) := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun a =>
      (measurableSet_lt measurable_const hc.1).inter (hbad i a)
  calc μ {ω | ∃ a < c.count ω, bad i ω (c.value ω a)}
      = ∫⁻ ω, {ω | ∃ a < c.count ω, bad i ω (c.value ω a)}.indicator 1 ω ∂μ :=
        (lintegral_indicator_one hS).symm
    _ ≤ ∫⁻ ω, ((c.truncationBad M δ).indicator 1 ω + δ⁻¹ * ∑ a ∈ Finset.range (c.count ω),
          c.weight ω a * (if bad i ω (c.value ω a) then 1 else 0)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ {ω | ∃ a < c.count ω, bad i ω (c.value ω a)}
        · rw [indicator_of_mem hω]
          by_cases hl : ω ∈ c.truncationBad M δ
          · rw [indicator_of_mem hl]
            exact le_self_add
          · obtain ⟨a, ha, hb⟩ := hω
            have hw : δ ≤ c.weight ω a := by
              by_contra h
              refine hl ?_
              rw [P343.truncationBad_eq c M h1]
              exact Or.inr (mem_iUnion.2 ⟨a, ha, not_le.1 h⟩)
            have h2 : δ ≤ ∑ a ∈ Finset.range (c.count ω),
                c.weight ω a * (if bad i ω (c.value ω a) then 1 else 0) := by
              refine le_trans ?_ (Finset.single_le_sum
                (f := fun a => c.weight ω a * (if bad i ω (c.value ω a) then 1 else 0))
                (fun _ _ => zero_le) (Finset.mem_range.2 ha))
              simpa [hb] using hw
            refine le_trans ?_ le_add_self
            exact (ENNReal.inv_mul_cancel h0.ne' hδt).symm.le.trans (mul_le_mul_right h2 _)
        · rw [indicator_of_notMem hω]
          exact zero_le
    _ = μ (c.truncationBad M δ) + δ⁻¹ * ∫⁻ ω, ∑ a ∈ Finset.range (c.count ω),
          c.weight ω a * (if bad i ω (c.value ω a) then 1 else 0) ∂μ := by
        rw [lintegral_add_left (measurable_one.indicator hB), lintegral_indicator_one hB,
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0.ne')]
    _ ≤ _ := by gcongr

theorem U9_uniform_tolerance_of : CriticalFK.S17.U9_uniform_tolerance := by
  intro I works θ hθ h
  by_contra hn
  push Not at hn
  choose f hf using fun n : ℕ => hn (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨δ, hδ, hw⟩ := h f
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (mul_pos hδ hθ)
  exact hf n (hw n _ (by positivity) hn')

theorem U9_shift_of : CriticalFK.S17.U9_shift := by
  refine ⟨fun A hA m α _ hα => ?_, fun ξ i m => ?_⟩
  · have hlarge : ∀ᶠ N : ℕ in atTop, (|m| : ℝ) / (1 / 2 - α) ≤ N :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [hA, hlarge] with N hN hl
    have hpos : 0 < 1 / 2 - α := by linarith
    rw [div_le_iff₀ hpos] at hl
    set B := (Finset.Icc (N : ℤ) (2 * N)).filter (fun i => i ∈ A)
    set B' := (Finset.Icc (N : ℤ) (2 * N)).filter (fun i => i + m ∈ A)
    -- the labels lost by the shift lie in two intervals of total length |m|
    have hsub : B ⊆ B'.image (fun i => i + m) ∪
        (Finset.Ico (N : ℤ) (N + m) ∪ Finset.Ioc (2 * N + m : ℤ) (2 * N)) := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      rw [Finset.mem_Icc] at hi1
      by_cases h : (N : ℤ) ≤ i - m ∧ i - m ≤ 2 * N
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨i - m, ?_, by ring⟩)
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 h, by simpa using hi2⟩
      · refine Finset.mem_union_right _ ?_
        rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
        omega
    have hcard : (B.card : ℤ) ≤ B'.card + |m| := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le (Finset.Ico (N : ℤ) (N + m))
        (Finset.Ioc (2 * N + m : ℤ) (2 * N))
      have h3 : (B'.image (fun i => i + m)).card ≤ B'.card := Finset.card_image_le
      rw [Int.card_Ico, Int.card_Ioc] at h2
      rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hcard' : (B.card : ℝ) ≤ B'.card + |(m : ℝ)| := by exact_mod_cast hcard
    have hN' : ((N : ℝ) + 1) / 2 ≤ B.card := hN
    have : (|m| : ℝ) ≤ N * (1 / 2 - α) := hl
    change α * ((N : ℝ) + 1) ≤ (B'.card : ℝ)
    nlinarith
  · rw [S18.weight, S18.weight, S18.weight, ← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring

end CriticalFK.P374
