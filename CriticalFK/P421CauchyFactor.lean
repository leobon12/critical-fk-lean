import CriticalFK.P421MixedHorizon

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P421

/-- A coordinate contributes its moment and, when selected, its survival event. -/
def scalarFactor (selected : Prop) [Decidable selected] (s t : ℝ≥0) (u θ : ℝ)
    (x : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  if selected → scalarSurvives x s u then ENNReal.ofReal (1+(scalarMax x t)^θ) else 0

lemma measurable_scalarFactor (selected : Prop) [Decidable selected]
    (s t : ℝ≥0) (u θ : ℝ) : Measurable (scalarFactor selected s t u θ) := by
  have he : MeasurableSet {x | selected → scalarSurvives x s u} := by
    by_cases h : selected
    · simpa [h] using measurableSet_scalarSurvives s u
    · simp [h]
  exact Measurable.ite he
    (measurable_const.add ((measurable_scalarMax t).pow_const θ)).ennreal_ofReal measurable_const

lemma scalarFactor_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hm : ∀ r, Measurable (X r)) (s t : ℝ≥0) (u θ : ℝ) :
    (∫⁻ ω, scalarFactor True s t u θ (fun r => X r ω) ∂μ) =
      ∫⁻ ω in {ω | scalarSurvives (fun r => X r ω) s u},
        ENNReal.ofReal (1+(scalarMax (fun r => X r ω) t)^θ) ∂μ := by
  have hA : MeasurableSet {ω | scalarSurvives (fun r => X r ω) s u} :=
    (measurableSet_scalarSurvives s u).preimage (measurable_pi_iff.mpr hm)
  rw [← lintegral_indicator hA]
  congr 1
  funext ω
  simp [scalarFactor, indicator_apply]

theorem cauchy_factor_moment {l θ U : ℝ} {c s : ℝ≥0}
    (hl : 0 < l) (hl1 : l < 1/2) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hU : 0 < U) (hc : 0 < c) (hs : 0 < s) (t : ℝ≥0) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → ℝ),
      (∀ r, Measurable (X r)) → (∀ ω, IsCadlag (fun r => X r ω)) →
      MoT.Lev.IsLevy X μ → (∀ r, μ.map (X r) = cauchyMeasure 0 (c*r)) →
      ∀ u, 0 < u → u ≤ U → ∀ (selected : Prop) [Decidable selected],
      (∫⁻ ω, scalarFactor selected s t u θ (fun r => X r ω) ∂μ) ≤
          ENNReal.ofReal (K*u^(if selected then l else 0)) := by
  obtain ⟨K, hK, H⟩ := cauchy_mixed_horizon_moment hl hl1 hθ hθ1 hU hc hs t
  obtain ⟨B, hB, HB⟩ := cauchy_scalarMax_moment hθ hθ1 c t
  refine ⟨max K B, lt_max_of_lt_left hK, fun Ω _ μ _ X hm hcad hX hlaw u hu huU b _ => ?_⟩
  by_cases hb : b
  · have he : scalarFactor b s t u θ = scalarFactor True s t u θ := by
      funext x
      simp [scalarFactor, hb]
    rw [he, scalarFactor_lintegral μ X hm, if_pos hb]
    refine (H Ω μ X hm hcad hX hlaw u hu huU).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.le _)
  · simp only [scalarFactor, hb, false_implies, if_true, if_false, Real.rpow_zero, mul_one]
    exact (HB Ω μ X hX hlaw).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

lemma scalarMax_sign {x : ℝ≥0 → ℝ} {σ : ℝ} (hσ : |σ| = 1) (t : ℝ≥0) :
    scalarMax (fun r => σ*x r) t = scalarMax x t := by
  unfold scalarMax
  congr 1
  funext r
  rw [abs_mul, hσ, one_mul]

lemma cauchy_sign {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → ℝ} {c : ℝ≥0}
    (hm : ∀ r, Measurable (X r)) (hX : MoT.Lev.IsLevy X μ)
    (hlaw : ∀ r, μ.map (X r) = cauchyMeasure 0 (c*r)) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    MoT.Lev.IsLevy (fun r ω => σ*X r ω) μ ∧
    ∀ r, μ.map (fun ω => σ*X r ω) = cauchyMeasure 0 (c*r) := by
  constructor
  · exact F04.Transfer.levy_scale hX σ
  · intro r
    rcases hσ with rfl | rfl
    · simpa using hlaw r
    · have he : μ.map (fun ω => -X r ω) = (μ.map (X r)).map (fun x => -x) :=
        (Measure.map_map measurable_neg (hm r)).symm
      simpa only [neg_one_mul, he, hlaw, P34.cauchy_neg]


end CriticalFK.P421
