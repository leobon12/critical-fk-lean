import CriticalFK.P421ShellGeometry
import CriticalFK.P421WordSurvival

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P421

lemma word_survival_uniform {l θ U c₁ c₂ : ℝ} (hl : 0 < l) (hl1 : l < 1/2)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hU : 0 < U) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u → u ≤ U →
      ∃ T₀ : ℝ, clockThreshold ≤ T₀ ∧ ∀ T, T₀ ≤ T →
      ∀ (n : ℕ) (b : Finset (Fin 2)) (σ : ℝ), c₁*T ≤ n → (n:ℝ) ≤ c₂*T →
      (σ = 1 ∨ σ = -1) →
      (∫⁻ v, wordSurvivalWeight b σ u θ (scale T) v ∂P33.wordLaw sideWeight n) ≤
        ENNReal.ofReal (C*u^(l*b.card)) := by
  obtain ⟨C,hC,H⟩ := word_survival_moment sideWeight_logTail hl hl1 hθ hθ1 hU hc₁ hc₂
  refine ⟨C,hC,fun u hu huU => ?_⟩
  have he (i : Finset (Fin 2) × Bool) := H i.1 (if i.2 then 1 else -1) u
    (by cases i.2 <;> simp) hu huU
  choose B hB HB using he
  obtain ⟨M,hM⟩ := Finite.bddAbove_range B
  refine ⟨max M clockThreshold, le_max_right _ _, fun T hT n b σ hn₁ hn₂ hσ => ?_⟩
  have hi (i) : B i ≤ T := (hM (Set.mem_range_self i)).trans ((le_max_left _ _).trans hT)
  rcases hσ with rfl | rfl
  · exact HB (b,true) T (hi _) n hn₁ hn₂
  · exact HB (b,false) T (hi _) n hn₁ hn₂

lemma shellMoment_le_word_product (n : Fin 2 → ℕ) (bits : Finset (Fin 2 × Fin 2))
    (sign : Fin 2 → ℤ) {θ D P allowance u : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hD : 0 ≤ D) (hDP : D ≤ P) (hP : 0 < P)
    (ha : allowance ≤ u*P) :
    S22.shellMoment n bits sign θ D P allowance ≤ 10 *
      (∫⁻ v, wordSurvivalWeight (directionBits bits 0) (sign 0) u θ P v ∂P33.wordLaw sideWeight (n 0)) *
      (∫⁻ v, wordSurvivalWeight (directionBits bits 1) (sign 1) u θ P v ∂P33.wordLaw sideWeight (n 1)) := by
  rw [S22.shellMoment, shellIntegral_eq]
  calc
    _ ≤ ∫⁻ v, 10 * (wordSurvivalWeight (directionBits bits 0) (sign 0) u θ P (v 0) *
        wordSurvivalWeight (directionBits bits 1) (sign 1) u θ P (v 1)) ∂pairedLaw n := by
      apply lintegral_mono
      intro v
      dsimp only
      split_ifs with h
      · have hs := shellSurvives_word n v bits sign ha h
        simp only [wordSurvivalWeight, if_pos (hs 0), if_pos (hs 1)]
        simpa only [mul_assoc] using shell_weight_product n v hθ hθ1 hD hDP hP
      · exact zero_le
    _ = _ := by
      rw [lintegral_const_mul _ (measurable_of_countable _), pairedLaw_lintegral_mul]
      ring

/-- The two independent directions retain the exponent for every selected bit. -/
theorem shell_survival_moment {l θ U c₁ c₂ : ℝ} (hl : 0 < l) (hl1 : l < 1/2)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hU : 0 < U) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u → u ≤ U →
      ∃ T₀ : ℝ, clockThreshold ≤ T₀ ∧ ∀ T, T₀ ≤ T →
      ∀ (D allowance : ℝ) (n : Fin 2 → ℕ) (bits : Finset (Fin 2 × Fin 2)) (sign : Fin 2 → ℤ),
      0 ≤ D → D ≤ scale T → allowance ≤ u*scale T →
      (∀ d, c₁*T ≤ n d ∧ (n d:ℝ) ≤ c₂*T) →
      (∀ d, sign d = 1 ∨ sign d = -1) →
      S22.shellMoment n bits sign θ D (scale T) allowance ≤
        ENNReal.ofReal (C*u^(l*bits.card)) := by
  obtain ⟨C,hC,H⟩ := word_survival_uniform hl hl1 hθ hθ1 hU hc₁ hc₂
  refine ⟨10*C*C, by positivity, fun u hu huU => ?_⟩
  obtain ⟨T₀,hT₀,HT⟩ := H u hu huU
  refine ⟨T₀,hT₀,fun T hT D allowance n bits sign hD hDP ha hn hsign => ?_⟩
  have hP : 0 < scale T := lt_trans (by norm_num) (scale_above_one (hT₀.trans hT))
  have H0 := HT T hT (n 0) (directionBits bits 0) (sign 0) (hn 0).1 (hn 0).2
    (by rcases hsign 0 with h | h <;> simp [h])
  have H1 := HT T hT (n 1) (directionBits bits 1) (sign 1) (hn 1).1 (hn 1).2
    (by rcases hsign 1 with h | h <;> simp [h])
  refine (shellMoment_le_word_product n bits sign hθ.le hθ1.le hD hDP hP ha).trans ?_
  calc
    _ ≤ 10 * ENNReal.ofReal (C*u^(l*(directionBits bits 0).card)) *
        ENNReal.ofReal (C*u^(l*(directionBits bits 1).card)) := by gcongr
    _ = _ := by
      have he : (10 : ℝ≥0∞) = ENNReal.ofReal 10 := by norm_num
      rw [he, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show 10*(C*u^(l*(directionBits bits 0).card))*(C*u^(l*(directionBits bits 1).card)) =
        (10*C*C)*(u^(l*(directionBits bits 0).card)*u^(l*(directionBits bits 1).card)) by ring,
        ← Real.rpow_add hu]
      congr 2
      rw [← mul_add, ← Nat.cast_add, directionBits_card]

end CriticalFK.P421
