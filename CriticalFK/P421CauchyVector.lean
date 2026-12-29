import CriticalFK.P421FactorGeometry
import CriticalFK.P162CauchyLaw

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P421
open S08

lemma vectorVersion_zero (w : S07.RawPath) (t : ℝ≥0) :
    vectorVersion w t 0 = (w.val t).1 := congrArg Prod.fst (P162.vectorVersion_eval w t)
lemma vectorVersion_one (w : S07.RawPath) (t : ℝ≥0) :
    vectorVersion w t 1 = (w.val t).2 := congrArg Prod.snd (P162.vectorVersion_eval w t)

lemma rawLimitLaw_zero : rawLimitLaw 0 = rawVectorLaw := by
  have he : translateVector 0 = id := by
    funext x
    apply GMCTilings.CadlagPath.ext
    funext t
    rw [P162.vector_eq_pair, P162.translateVector_eval, zero_add,
      ← P162.vector_eq_pair]
    rfl
  rw [rawLimitLaw, he, Measure.map_id]

/-- Each selected coordinate gives one survival exponent. Independence is used
for the limiting Cauchy coordinates, not for the two coordinates of a raw move. -/
theorem cauchy_vector_moment {l θ U : ℝ} {s : ℝ≥0}
    (hl : 0 < l) (hl1 : l < 1/2) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hU : 0 < U) (hs : 0 < s) (t : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, 0 < u → u ≤ U →
      ∀ b : Finset (Fin 2), ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (∫⁻ x, survivalWeight b σ s t u θ 2 x ∂rawLimitLaw 0) ≤
        ENNReal.ofReal (C*u^(l*b.card)) := by
  let c : ℝ≥0 := ⟨Real.pi/2, by positivity⟩
  have hc : 0 < c := by change (0:ℝ) < Real.pi/2; positivity
  obtain ⟨K,hK,H⟩ := cauchy_factor_moment hl hl1 hθ hθ1 hU hc hs t
  refine ⟨4*K*K, by positivity, fun u hu huU b σ hσ => ?_⟩
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let μ := S07.rawCauchyLaw
  letI : IsProbabilityMeasure μ := P162.rawCauchy_spec.1
  let L : ℝ≥0 → S07.RawPath → ℝ := fun r w => (w.val r).1
  let R : ℝ≥0 → S07.RawPath → ℝ := fun r w => (w.val r).2
  have hmL r : Measurable (L r) :=
    ((measurable_pi_apply r).comp measurable_subtype_coe).fst
  have hmR r : Measurable (R r) :=
    ((measurable_pi_apply r).comp measurable_subtype_coe).snd
  have hcL w : IsCadlag (fun r => L r w) := w.property.continuous_comp continuous_fst
  have hcR w : IsCadlag (fun r => R r w) := w.property.continuous_comp continuous_snd
  have lawL r : μ.map (L r) = cauchyMeasure 0 (c*r) :=
    (P162.rawCauchy_spec.2.2.2.2.1 r).map_eq
  have lawR r : μ.map (R r) = cauchyMeasure 0 (c*r) :=
    (P162.rawCauchy_spec.2.2.2.2.2 r).map_eq
  have hL := cauchy_sign hmL P162.rawCauchy_spec.2.1 lawL hσ
  have hR := cauchy_sign hmR P162.rawCauchy_spec.2.2.1 lawR hσ
  let F := scalarFactor ((0 : Fin 2) ∈ b) s t u θ
  let G := scalarFactor ((1 : Fin 2) ∈ b) s t u θ
  let X : S07.RawPath → ℝ≥0 → ℝ := fun w r => σ*L r w
  let Y : S07.RawPath → ℝ≥0 → ℝ := fun w r => σ*R r w
  have hmX : Measurable X := measurable_pi_iff.mpr fun r => measurable_const.mul (hmL r)
  have hmY : Measurable Y := measurable_pi_iff.mpr fun r => measurable_const.mul (hmR r)
  have hF : Measurable F := measurable_scalarFactor ..
  have hG : Measurable G := measurable_scalarFactor ..
  have hXs r : Measurable (fun w => σ*L r w) := measurable_const.mul (hmL r)
  have hYs r : Measurable (fun w => σ*R r w) := measurable_const.mul (hmR r)
  have hXc w : IsCadlag (X w) :=
    (hcL w).continuous_comp (continuous_const.mul continuous_id)
  have hYc w : IsCadlag (Y w) :=
    (hcR w).continuous_comp (continuous_const.mul continuous_id)
  have h1 := H S07.RawPath μ (fun r w => σ*L r w) hXs hXc hL.1 hL.2
    u hu huU ((0 : Fin 2) ∈ b)
  have h2 := H S07.RawPath μ (fun r w => σ*R r w) hYs hYc hR.1 hR.2
    u hu huU ((1 : Fin 2) ∈ b)
  have hi : IndepFun X Y μ := P162.rawCauchy_spec.2.2.2.1.comp
    (measurable_pi_iff.mpr fun r => measurable_const.mul (measurable_pi_apply r))
    (measurable_pi_iff.mpr fun r => measurable_const.mul (measurable_pi_apply r))
  have he := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (hF.comp hmX) (hG.comp hmY) (hi.comp hF hG)
  rw [rawLimitLaw_zero, rawVectorLaw,
    lintegral_map (measurable_survivalWeight ..) P162.measurable_vectorVersion]
  calc
    _ ≤ ∫⁻ w, (4 : ℝ≥0∞)*(F (X w)*G (Y w)) ∂μ := by
      apply lintegral_mono
      intro w
      simpa only [vectorVersion_zero, vectorVersion_one, F, G, X, Y, L, R, mul_assoc] using
        survivalWeight_le_factors (vectorVersion w) b hσabs hθ.le hθ1.le s t u
    _ = 4*((∫⁻ w, F (X w) ∂μ)*(∫⁻ w, G (Y w) ∂μ)) := by
      rw [lintegral_const_mul (f := fun w => F (X w)*G (Y w)) _
        ((hF.comp hmX).mul (hG.comp hmY))]
      exact congrArg (fun z : ℝ≥0∞ => 4*z) he
    _ ≤ 4*(ENNReal.ofReal (K*u^(if (0 : Fin 2) ∈ b then l else 0))*
        ENNReal.ofReal (K*u^(if (1 : Fin 2) ∈ b then l else 0))) := by
      gcongr
    _ = _ := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      rw [show K*u^(if (0 : Fin 2) ∈ b then l else 0)*
          (K*u^(if (1 : Fin 2) ∈ b then l else 0)) = K*K*
          (u^(if (0 : Fin 2) ∈ b then l else 0)*u^(if (1 : Fin 2) ∈ b then l else 0)) by ring,
        ← Real.rpow_add hu, fin_two_selection_exponent]
      ring

end CriticalFK.P421
