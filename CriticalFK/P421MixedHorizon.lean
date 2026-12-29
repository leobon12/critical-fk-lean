import CriticalFK.P421CauchyMoment
import Mathlib.Analysis.MeanInequalitiesPow

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P421

lemma scalar_weight_split {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (s t : ℝ≥0)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ENNReal.ofReal (1+(scalarMax x t)^θ) ≤
      ENNReal.ofReal (1+(scalarMax x s)^θ) +
        ENNReal.ofReal (1+(scalarMax (fun r => x (s+r)-x s) t)^θ) := by
  have h0 := scalarMax_nonneg x s
  have h1 := scalarMax_nonneg (fun r => x (s+r)-x s) t
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := Real.rpow_le_rpow (scalarMax_nonneg x t) (scalarMax_split hx s t) hθ
  have h2 := Real.rpow_add_le_add_rpow (scalarMax_nonneg x s)
    (scalarMax_nonneg (fun r => x (s+r)-x s) t) hθ hθ1
  linarith

/-- The survival horizon and the maximum horizon may be different fixed
positive times. Only the increments after the survival horizon are factored. -/
theorem cauchy_mixed_horizon_moment {l θ U : ℝ} {c s : ℝ≥0}
    (hl : 0 < l) (hl1 : l < 1/2) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hU : 0 < U) (hc : 0 < c) (hs : 0 < s) (t : ℝ≥0) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → ℝ),
      (∀ r, Measurable (X r)) → (∀ ω, IsCadlag (fun r => X r ω)) →
      MoT.Lev.IsLevy X μ → (∀ r, μ.map (X r) = cauchyMeasure 0 (c*r)) →
      ∀ u, 0 < u → u ≤ U →
      (∫⁻ ω in {ω | scalarSurvives (fun r => X r ω) s u},
        ENNReal.ofReal (1+(scalarMax (fun r => X r ω) t)^θ) ∂μ) ≤
          ENNReal.ofReal (K*u^l) := by
  obtain ⟨K, hK, H⟩ := cauchy_same_horizon_moment hl hl1 hθ hθ1 hU hc hs
  obtain ⟨B, hB, HB⟩ := cauchy_scalarMax_moment hθ hθ1 c t
  refine ⟨K*(1+B), by positivity, fun Ω _ μ _ X hm hcad hX hlaw u hu huU => ?_⟩
  let A := {ω | scalarSurvives (fun r => X r ω) s u}
  let Z := fun r ω => X (s+r) ω-X s ω
  have hmZ r : Measurable (Z r) := (hm _).sub (hm _)
  have hZ := P34.levy_shift hX hcad s
  have hlawZ r : μ.map (Z r) = cauchyMeasure 0 (c*r) := by
    have he := (hX.stat s (s+r) le_self_add).map_eq
    simpa only [add_tsub_cancel_left, hlaw, Z] using he
  have hA : MeasurableSet A := (measurableSet_scalarSurvives s u).preimage
    (measurable_pi_iff.mpr hm)
  have hW r : Measurable (fun ω => ENNReal.ofReal (1+(scalarMax (fun v => X v ω) r)^θ)) :=
    (measurable_const.add (((measurable_scalarMax r).comp
      (measurable_pi_iff.mpr hm)).pow_const θ)).ennreal_ofReal
  have hWZ : Measurable (fun ω => ENNReal.ofReal (1+(scalarMax (fun v => Z v ω) t)^θ)) :=
    (measurable_const.add (((measurable_scalarMax t).comp
      (measurable_pi_iff.mpr hmZ)).pow_const θ)).ennreal_ofReal
  have hfirst := H Ω μ X hcad hX hlaw u hu huU
  have hprob : μ A ≤ ENNReal.ofReal (K*u^l) := by
    refine le_trans ?_ hfirst
    calc μ A = ∫⁻ _ in A, (1 : ℝ≥0∞) ∂μ := by simp
      _ ≤ _ := lintegral_mono fun ω => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
          (Real.rpow_nonneg (scalarMax_nonneg _ _) _))
  have hi : IndepFun (A.indicator (fun _ => (1 : ℝ≥0∞)))
      (fun ω => ENNReal.ofReal (1+(scalarMax (fun v => Z v ω) t)^θ)) μ := by
    let p : (Iic s → ℝ) → ℝ≥0 → ℝ := fun w r => w ⟨min r s, show min r s ≤ s from min_le_right r s⟩
    let F : (Iic s → ℝ) → ℝ≥0∞ :=
      {w | scalarSurvives (p w) s u}.indicator (fun _ => 1)
    have hp : Measurable p := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have hF : Measurable F := measurable_const.indicator
      ((measurableSet_scalarSurvives s u).preimage hp)
    have hG : Measurable (fun w : ℝ≥0 → ℝ => ENNReal.ofReal (1+(scalarMax w t)^θ)) :=
      (measurable_const.add ((measurable_scalarMax t).pow_const θ)).ennreal_ofReal
    have H' := (F04.Markov.scalar_past_future hX hm s).comp hF hG
    have he : F ∘ (fun ω (v : Iic s) => X v ω) = A.indicator (fun _ => 1) := by
      funext ω
      have hsup : scalarSup (fun r => -X (min r s) ω) s =
          scalarSup (fun r => -X r ω) s := by
        unfold scalarSup P34.dsup
        congr 1
        · apply iSup_congr
          intro r
          simp only [min_eq_left r.property.2]
        · simp only [min_self]
      simp only [Function.comp_def, F, indicator_apply, mem_ofPred_eq, scalarSurvives, p]
      change (if scalarSup (fun r => -X (min r s) ω) s ≤ u then 1 else 0) = _
      rw [hsup]
      rfl
    simpa only [he, Function.comp_def, Z] using H'
  have hfuture : (∫⁻ ω in A, ENNReal.ofReal (1+(scalarMax (fun v => Z v ω) t)^θ) ∂μ) ≤
      ENNReal.ofReal (K*u^l)*ENNReal.ofReal B := by
    have he := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (measurable_const.indicator hA) hWZ hi
    have he' : (∫⁻ ω in A, ENNReal.ofReal (1+(scalarMax (fun v => Z v ω) t)^θ) ∂μ) =
        μ A * ∫⁻ ω, ENNReal.ofReal (1+(scalarMax (fun v => Z v ω) t)^θ) ∂μ := by
      have heI : (fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) ω *
          ENNReal.ofReal (1+(scalarMax (fun v => Z v ω) t)^θ)) =
          A.indicator (fun ω => ENNReal.ofReal (1+(scalarMax (fun v => Z v ω) t)^θ)) := by
        funext ω
        by_cases h : ω ∈ A <;> simp [h]
      simp only [Pi.mul_apply] at he
      rw [heI, lintegral_indicator hA, lintegral_indicator hA] at he
      simpa using he
    rw [he']
    exact mul_le_mul hprob (HB Ω μ Z hZ hlawZ) zero_le zero_le
  calc
    _ ≤ ∫⁻ ω in A, ENNReal.ofReal (1+(scalarMax (fun v => X v ω) s)^θ) +
        ENNReal.ofReal (1+(scalarMax (fun v => Z v ω) t)^θ) ∂μ :=
      lintegral_mono fun ω => scalar_weight_split (hcad ω) s t hθ.le hθ1.le
    _ = (∫⁻ ω in A, ENNReal.ofReal (1+(scalarMax (fun v => X v ω) s)^θ) ∂μ) +
        ∫⁻ ω in A, ENNReal.ofReal (1+(scalarMax (fun v => Z v ω) t)^θ) ∂μ :=
      lintegral_add_left (hW s) _
    _ ≤ ENNReal.ofReal (K*u^l) + ENNReal.ofReal (K*u^l)*ENNReal.ofReal B :=
      add_le_add hfirst hfuture
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end CriticalFK.P421
