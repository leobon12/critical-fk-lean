import CriticalFK.P421FiniteSurvival

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P421
open S08

def wordSurvivalWeight {n : ℕ} (b : Finset (Fin 2)) (σ u θ P : ℝ)
    (v : Fin n → RawMove) : ℝ≥0∞ :=
  if wordSurvives v b σ (u*P) then ENNReal.ofReal (1+(wordMaximum v/P)^θ) else 0

lemma wordSurvivalWeight_le_path {T c₁ c₂ : ℝ} (hT : clockThreshold ≤ T)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (n : ℕ) (hn₁ : c₁*T ≤ n) (hn₂ : (n:ℝ) ≤ c₂*T)
    (b : Finset (Fin 2)) (σ u : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (w : RawSequence) :
    wordSurvivalWeight b σ u θ (scale T) (fun i : Fin n => w i) ≤
      survivalWeight b σ (NNReal.mk c₁ hc₁.le) (NNReal.mk (2*c₂) (by positivity)) u θ 0
        (rawSequencePath (scale T) 0 w) := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (clockThreshold_two.trans hT)
  have hP := scale_above_one hT
  have hfloor : ⌊((NNReal.mk c₁ hc₁.le) : ℝ≥0)/P162.mesh (scale T)⌋₊ ≤ n := by
    exact_mod_cast (floor_time_le hT (NNReal.mk c₁ hc₁.le)).trans hn₁
  have htime : (n:ℝ≥0)*P162.mesh (scale T) ≤ ((NNReal.mk (2*c₂) (by positivity)) : ℝ≥0) := by
    have hm := mesh_scale_bounds hT
    have hnc := mul_le_mul hn₂ hm.2 (by positivity : (0:ℝ) ≤ P162.mesh (scale T))
      (by positivity : 0 ≤ c₂*T)
    have he : c₂*T*(2/T) = 2*c₂ := by field_simp [ne_of_gt hT0]
    rw [he] at hnc
    exact_mod_cast hnc
  unfold wordSurvivalWeight
  split_ifs with h
  · have hs := wordSurvives_raw hP w n b σ u (NNReal.mk c₁ hc₁.le) hfloor h
    rw [survivalWeight, if_pos hs, add_zero]
    exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl
      (Real.rpow_le_rpow (div_nonneg (wordMaximum_nonneg _) (by linarith))
        (wordMaximum_raw_le hP w n _ htime) hθ))
  · exact zero_le

/-- A finite raw word can be tested against the infinite independent sequence.
Both its length bounds and its maximum are controlled on fixed time horizons. -/
theorem word_survival_moment {q : ℤ → ℝ} (hq : P33.LogTail q)
    {l θ U c₁ c₂ : ℝ} (hl : 0 < l) (hl1 : l < 1/2)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hU : 0 < U)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Finset (Fin 2)) (σ u : ℝ),
      (σ = 1 ∨ σ = -1) → 0 < u → u ≤ U →
      ∃ T₀ : ℝ, clockThreshold ≤ T₀ ∧ ∀ T, T₀ ≤ T →
      ∀ n : ℕ, c₁*T ≤ n → (n:ℝ) ≤ c₂*T →
        (∫⁻ v, wordSurvivalWeight b σ u θ (scale T) v ∂P33.wordLaw q n) ≤
          ENNReal.ofReal (C*u^(l*b.card)) := by
  obtain ⟨C,hC,H⟩ := scaledPathLaw_survival hq hl hl1 hθ hθ1 hU
    (S := (NNReal.mk c₁ hc₁.le)) (by exact hc₁) (NNReal.mk (2*c₂) (by positivity))
  refine ⟨C,hC,fun b σ u hσ hu huU => ?_⟩
  obtain ⟨T₀,hT₀,HT⟩ := H b σ u hσ hu huU
  refine ⟨T₀,hT₀,fun T hT n hn₁ hn₂ => ?_⟩
  rw [← sequenceLaw_lintegral_prefix hq n
    (wordSurvivalWeight b σ u θ (scale T))]
  refine le_trans (lintegral_mono fun w =>
    wordSurvivalWeight_le_path (hT₀.trans hT) hc₁ hc₂ n hn₁ hn₂ b σ u hθ.le w) ?_
  have H' := HT T hT
  rw [scaledPathLaw, lintegral_map
    (measurable_survivalWeight b σ (NNReal.mk c₁ hc₁.le)
      (NNReal.mk (2*c₂) (by positivity)) u θ 0)
    (P162.measurable_rawSequencePath _ _)] at H'
  exact H' 

end CriticalFK.P421
