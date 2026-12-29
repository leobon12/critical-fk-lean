import CriticalFK.P93BaseNeg
import CriticalFK.P93BasePos

/-! From the reference interval to all compact intervals inside, for the
reflected field alone; then for the field with a controlled correction. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open MoT.S03A9A
open scoped NNReal ENNReal Classical

namespace CriticalFK.P93

variable {x r : ℝ}

theorem interval_neg (hC : S04.U4_2_local_chaos) (hr : 0 < r) {y s : ℝ} (hs : 0 < s)
    (hle : ballW y s ≤ ballW x r) {q : ℝ} (hq : 0 < q) :
    ∃ γ₀ ∈ Ico (0 : ℝ) 2, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
      ∫⁻ T, mass γ x r T (mid y s) ^ (-q) ∂law x r ≤ C := by
  obtain ⟨Y, D, hY, hYl, hDf, h⟩ := one_copy (x := x) hr hs hle (2 * q)
  obtain ⟨γ₀, hγ₀, C, hCt, hb⟩ := base_neg (x := x) hC hr (q := 2 * q) (by linarith)
  refine ⟨γ₀, hγ₀, ∫⁻ T, D T ∂law x r + C, ENNReal.add_lt_top.2 ⟨hDf.lt_top, hCt⟩, fun γ hγ => ?_⟩
  have hF : Measurable fun T : Fld (ballW x r) => mass γ x r T (mid x r) ^ (-(2 * q)) :=
    (measurable_mass γ x r measurableSet_Ioo).pow_const _
  calc ∫⁻ T, mass γ x r T (mid y s) ^ (-q) ∂law x r
      ≤ ∫⁻ T, (D T + mass γ x r (Y T) (mid x r) ^ (-(2 * q))) ∂law x r := by
        refine lintegral_mono_ae ?_
        filter_upwards [h γ ⟨hγ₀.1.trans_lt hγ.1, hγ.2⟩] with T ⟨k, _, h1, h2, _⟩
        exact (neg_rpow_le hq h2).trans (by gcongr)
    _ = ∫⁻ T, D T ∂law x r + ∫⁻ T, mass γ x r (Y T) (mid x r) ^ (-(2 * q)) ∂law x r :=
        lintegral_add_right _ (hF.comp hY)
    _ ≤ _ := by
        gcongr
        rw [← lintegral_map hF hY, hYl]
        exact hb γ hγ

/-- One exponent for all intervals inside. -/
theorem interval_pos (hC : S04.U4_2_local_chaos) (hr : 0 < r) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ y s : ℝ, 0 < s → ballW y s ≤ ballW x r →
      ∃ γ₀ ∈ Ico (0 : ℝ) 2, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
        ∫⁻ T, mass γ x r T (mid y s) ^ p ∂law x r ≤ C := by
  obtain ⟨p, hp, hp1, γ₀, hγ₀, C, hCt, hb⟩ := base_pos (x := x) hC hr
  refine ⟨p / 2, by linarith, by linarith, fun y s hs hle => ?_⟩
  obtain ⟨Y, D, hY, hYl, hDf, h⟩ := one_copy (x := x) hr hs hle p
  refine ⟨γ₀, hγ₀, ∫⁻ T, D T ∂law x r + C, ENNReal.add_lt_top.2 ⟨hDf.lt_top, hCt⟩, fun γ hγ => ?_⟩
  have hF : Measurable fun T : Fld (ballW x r) => mass γ x r T (mid x r) ^ p :=
    (measurable_mass γ x r measurableSet_Ioo).pow_const _
  calc ∫⁻ T, mass γ x r T (mid y s) ^ (p / 2) ∂law x r
      ≤ ∫⁻ T, (D T + mass γ x r (Y T) (mid x r) ^ p) ∂law x r := by
        refine lintegral_mono_ae ?_
        filter_upwards [h γ ⟨hγ₀.1.trans_lt hγ.1, hγ.2⟩] with T ⟨k, _, h1, _, h2⟩
        refine (ENNReal.rpow_le_rpow h2 (by linarith)).trans
          ((mul_rpow_le (by linarith) _ _).trans ?_)
        rw [show 2 * (p / 2) = p by ring, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
          ← Real.exp_mul, mul_comm k]
        gcongr
    _ = ∫⁻ T, D T ∂law x r + ∫⁻ T, mass γ x r (Y T) (mid x r) ^ p ∂law x r :=
        lintegral_add_right _ (hF.comp hY)
    _ ≤ _ := by
        gcongr
        rw [← lintegral_map hF hY, hYl]
        exact hb γ hγ

theorem exists_ball {t : ℝ} (ht : t ∈ Ioo (x - r) (x + r)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ δ ∧ ballW t s ≤ ballW x r := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball (t : ℂ) (real_ball.2 ht)
  exact ⟨min ρ δ, lt_min hρ hδ, min_le_right _ _,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hb⟩

/-- A positive moment for every compact part of the diameter. -/
theorem compact_pos (hC : S04.U4_2_local_chaos) (hr : 0 < r) {K : Set ℝ} (hK : IsCompact K)
    (hKI : K ⊆ Ioo (x - r) (x + r)) :
    ∃ p : ℝ, 0 < p ∧ ∃ γ₀ ∈ Ico (0 : ℝ) 2, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
        ∫⁻ T, mass γ x r T K ^ p ∂law x r ≤ C := by
  obtain ⟨p, hp, hp1, hi⟩ := interval_pos (x := x) hC hr
  let good : Set ℝ → Prop := fun S => ∃ B : Set ℝ, MeasurableSet B ∧ S ⊆ B ∧
    ∃ γ₀ ∈ Ico (0 : ℝ) 2, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
      ∫⁻ T, mass γ x r T B ^ p ∂law x r ≤ C
  have key : good K := by
    refine hK.induction_on (p := good) ?_ ?_ ?_ ?_
    · refine ⟨∅, MeasurableSet.empty, Subset.rfl, 0, ⟨le_rfl, two_pos⟩, 0, by simp, fun γ _ => ?_⟩
      simp [mass, ENNReal.zero_rpow_of_pos hp]
    · rintro S S' hS ⟨B, hB, hSB, h⟩
      exact ⟨B, hB, hS.trans hSB, h⟩
    · rintro S S' ⟨B, hB, hSB, γ₁, h₁, C₁, c₁, b₁⟩ ⟨B', hB', hSB', γ₂, h₂, C₂, c₂, b₂⟩
      refine ⟨B ∪ B', hB.union hB', union_subset_union hSB hSB', max γ₁ γ₂,
        ⟨le_max_of_le_left h₁.1, max_lt h₁.2 h₂.2⟩, C₁ + C₂, ENNReal.add_lt_top.2 ⟨c₁, c₂⟩,
        fun γ hγ => ?_⟩
      calc ∫⁻ T, mass γ x r T (B ∪ B') ^ p ∂law x r
          ≤ ∫⁻ T, (mass γ x r T B ^ p + mass γ x r T B' ^ p) ∂law x r :=
            lintegral_mono fun T => (ENNReal.rpow_le_rpow (measure_union_le _ _) hp.le).trans
              (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1)
        _ = _ := lintegral_add_left ((measurable_mass γ x r hB).pow_const p) _
        _ ≤ _ := add_le_add (b₁ γ ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩)
            (b₂ γ ⟨(le_max_right _ _).trans_lt hγ.1, hγ.2⟩)
    · intro t ht
      obtain ⟨s, hs, -, hle⟩ := exists_ball (hKI ht) one_pos
      exact ⟨mid t s, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),
        mid t s, measurableSet_Ioo, Subset.rfl, hi t s hs hle⟩
  obtain ⟨B, -, hKB, γ₀, hγ₀, C, hCt, hb⟩ := key
  exact ⟨p, hp, γ₀, hγ₀, C, hCt, fun γ hγ => (lintegral_mono fun T =>
    ENNReal.rpow_le_rpow (measure_mono hKB) hp.le).trans (hb γ hγ)⟩

/-- Every negative moment for every open interval inside. -/
theorem open_neg (hC : S04.U4_2_local_chaos) (hr : 0 < r) {a b : ℝ} (hab : a < b)
    (hI : Ioo a b ⊆ Ioo (x - r) (x + r)) {q : ℝ} (hq : 0 < q) :
    ∃ γ₀ ∈ Ico (0 : ℝ) 2, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
        ∫⁻ T, mass γ x r T (Ioo a b) ^ (-q) ∂law x r ≤ C := by
  obtain ⟨s, hs, hsl, hle⟩ := exists_ball (x := x) (r := r)
    (hI (show (a + b) / 2 ∈ Ioo a b from ⟨by linarith, by linarith⟩)) (sub_pos.2 hab)
  obtain ⟨γ₀, hγ₀, C, hCt, hb⟩ := interval_neg (x := x) hC hr hs hle hq
  have hsub : mid ((a + b) / 2) s ⊆ Ioo a b := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  exact ⟨γ₀, hγ₀, C, hCt, fun γ hγ => (lintegral_mono fun T => neg_antitone hq
    (measure_mono hsub)).trans (hb γ hγ)⟩

end CriticalFK.P93
