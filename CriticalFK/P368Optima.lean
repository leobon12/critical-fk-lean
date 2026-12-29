import CriticalFK.P369Budgets

/-! P368. U9.optima: the finite optima are attained by the weak comparisons. No hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P368
open S17

/-- The upper comparisons are closed under limits of the factor. -/
theorem upper_of_tendsto {Ω O W} [MeasurableSpace Ω] {μ : Measure Ω} {E : PassageData Ω O W}
    {D : Ω → P02.Distance O} {u : ℕ → ℝ≥0∞} {C : ℝ≥0} (hu : ∀ n, finiteUpper μ E D (u n))
    (hl : Tendsto u atTop (𝓝 C)) : Upper μ E D C := by
  choose v hv hU using hu
  filter_upwards [ae_all_iff.2 hU] with ω h
  rw [P369.upperAt_iff_budget]
  intro γ hn hf p hp
  refine ge_of_tendsto' (ENNReal.Tendsto.mul_const hl (Or.inr hf.ne)) fun n => ?_
  rw [← hv n]
  exact P369.upperAt_iff_budget.1 (h n) γ hn hf p hp

/-- The lower comparisons are closed under limits of the factor. -/
theorem lower_of_tendsto {Ω O W} [MeasurableSpace Ω] {μ : Measure Ω} {E : PassageData Ω O W}
    {D : Ω → P02.Distance O} {u : ℕ → ℝ≥0∞} {c : ℝ≥0} (hu : ∀ n, finiteLower μ E D (u n))
    (hl : Tendsto u atTop (𝓝 c)) : Lower μ E D c := by
  by_cases hc : c = 0
  · subst hc
    exact Eventually.of_forall fun ω => lowerAt_zero E (D ω) ω
  choose v hv hU using hu
  filter_upwards [ae_all_iff.2 hU] with ω h
  rw [P369.lowerAt_iff_budget]
  intro K hK x y
  refine le_of_tendsto' (ENNReal.Tendsto.mul_const hl
    (Or.inl (by exact_mod_cast hc))) fun n => ?_
  rw [← hv n]
  exact P369.lowerAt_iff_budget.1 (h n) K hK x y

theorem lower_mono {Ω O W} [MeasurableSpace Ω] {μ : Measure Ω} {E : PassageData Ω O W}
    {D : Ω → P02.Distance O} {c c' : ℝ≥0} (h : c ≤ c') (hl : Lower μ E D c') :
    Lower μ E D c := by
  filter_upwards [hl] with ω hω
  rw [P369.lowerAt_iff_budget] at hω ⊢
  intro K hK x y
  refine le_trans ?_ (hω K hK x y)
  gcongr

/-- U9.optima, exactly as stated. No hypotheses. -/
theorem U9_optima_of : S17.U9_optima := by
  intro Ω _ O W μ E D
  have h0 : ({c | finiteLower μ E D c} : Set ℝ≥0∞).Nonempty :=
    ⟨0, 0, rfl, Eventually.of_forall fun ω => lowerAt_zero E (D ω) ω⟩
  refine ⟨fun C hC => ?_, fun c hc => ?_, fun h c => ?_⟩
  · have hne : ({C | finiteUpper μ E D C} : Set ℝ≥0∞).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [S18.upperOptimum, h, sInf_empty] at hC
      exact ENNReal.coe_ne_top hC.symm
    obtain ⟨u, -, hu, hm⟩ := exists_seq_tendsto_sInf hne (OrderBot.bddBelow _)
    rw [S18.upperOptimum] at hC
    rw [hC] at hu
    exact upper_of_tendsto hm hu
  · obtain ⟨u, -, hu, hm⟩ := exists_seq_tendsto_sSup h0 (OrderTop.bddAbove _)
    rw [S18.lowerOptimum] at hc
    rw [hc] at hu
    exact lower_of_tendsto hm hu
  · have h1 : (c : ℝ≥0∞) < sSup {c | finiteLower μ E D c} := by
      rw [S18.lowerOptimum] at h
      rw [h]
      exact ENNReal.coe_lt_top
    obtain ⟨a, ⟨c', rfl, hl⟩, ha⟩ := lt_sSup_iff.1 h1
    exact lower_mono (by exact_mod_cast ha.le) hl

end CriticalFK.P368
