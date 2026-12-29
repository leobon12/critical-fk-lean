import CriticalFK.P93Copies
import CriticalFK.P93Limit

/-! The reference mass (middle half of the diameter): every negative
moment, uniformly for parameters near two. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open MoT.S03A9A
open scoped NNReal ENNReal Classical

namespace CriticalFK.P93

/-- Two independent copies, on an abstract space. -/
theorem neg_of_copies {E : Type} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {F : E → ℝ≥0∞} (hF : Measurable F) {Y : Fin 2 → E → E} {D : E → ℝ≥0∞}
    (hY : ∀ i, Measurable (Y i)) (hYl : ∀ i, μ.map (Y i) = μ) (hD : Measurable D)
    (hi : IndepFun (Y 0) (Y 1) μ) (hiD : IndepFun (fun T => (Y 0 T, Y 1 T)) D μ)
    {q : ℝ} (hq : 0 < q) {A : ℝ≥0∞} (hA : A = 1 + ∫⁻ T, D T ∂μ) (hAt : A ≠ ⊤)
    {δ : ℝ≥0∞} (hP : μ {T | F T < δ} ≤ (2 * A)⁻¹)
    (hb : ∀ i, ∀ᵐ T ∂μ, ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal (b ^ (-q)) ≤ D T ∧
      ENNReal.ofReal b * F (Y i T) ≤ F T) :
    ∫⁻ T, F T ^ (-q) ∂μ ≤ 2 * (A * δ ^ (-q)) := by
  have hl : ∀ i, μ.map (fun T => F (Y i T)) = μ.map F := fun i =>
    (Measure.map_map hF (hY i)).symm.trans (by rw [hYl i])
  have hpair : Measurable fun p : E × E => (F p.1, F p.2) :=
    (hF.comp measurable_fst).prodMk (hF.comp measurable_snd)
  refine neg_moment_bound hq hF (hF.comp (hY 0)) (hF.comp (hY 1)) hD (hl 0) (hl 1)
    (hi.comp hF hF) (hiD.comp hpair measurable_id) hA hAt ?_ (hb 0) (hb 1)
  refine (measure_mono fun T hT' => ?_).trans hP
  by_contra hn
  exact absurd hT' (not_lt.2 (neg_antitone hq (not_lt.1 hn)))

variable {x r : ℝ}

theorem mid_sub (hr : 0 < r) : Icc (x - r / 2) (x + r / 2) ⊆ Ioo (x - r) (x + r) :=
  fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Every negative moment of the reference mass, uniformly near two.** -/
theorem base_neg (hC : S04.U4_2_local_chaos) (hr : 0 < r) {q : ℝ} (hq : 0 < q) :
    ∃ γ₀ ∈ Ico (0 : ℝ) 2, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
      ∫⁻ T, mass γ x r T (mid x r) ^ (-q) ∂law x r ≤ C := by
  obtain ⟨Y, D, hY, hYl, hD, hi, hiD, hDf, hb⟩ := two_copies (x := x) hr q
  have hAt : 1 + ∫⁻ T, D T ∂law x r ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hDf⟩
  obtain ⟨γ₀, δ, hγ₀, hδ, ht⟩ := below_lower (P := law x r) hC (flat_half x r)
    (meas_even (law_gff x r)).aemeasurable (loc_even (law_gff x r))
    (show x - r / 2 < x + r / 2 by linarith) (mid_sub hr) (ε := (2 * (1 + ∫⁻ T, D T ∂law x r))⁻¹)
    (ENNReal.inv_pos.2 (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hAt))
  have hT : ENNReal.ofReal δ ^ (-q) < ⊤ := by
    rw [ENNReal.ofReal_rpow_of_pos hδ]; exact ENNReal.ofReal_lt_top
  exact ⟨max γ₀ 0, ⟨le_max_right _ _, max_lt hγ₀ two_pos⟩, _,
    ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top hAt.lt_top hT), fun γ hγ =>
    neg_of_copies (measurable_mass γ x r measurableSet_Ioo) hY hYl hD hi hiD hq rfl hAt
      (ht γ ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩)
      (hb γ ⟨(le_max_right _ _).trans_lt hγ.1, hγ.2⟩)⟩

end CriticalFK.P93
