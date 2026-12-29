import CriticalFK.P125Pair
import CriticalFK.P125Tilt
import CriticalFK.P125Indep
import SmallGammaGeodesics.CC.Prop21

/-! P125. The general moment bound under the endpoint tilt for quantities read in the unit chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT MoT.S03F1
open scoped ENNReal Classical

namespace CriticalFK.P125
open S06 (scale)
open S04 (gaussianTilt pinnedLaw enlargedInterval)

/-- The law of the even field in the fixed box. -/
def boxLaw : Measure (Fld Vw) := wp.map (evenFld Vw)

lemma even_measurable : Measurable (evenFld Vw : PlaneField → Fld Vw) := measurable_evenFld top_star le_top

instance : IsProbabilityMeasure boxLaw := (Measure.isProbabilityMeasure_map_iff even_measurable.aemeasurable).2 inferInstance

lemma rec_norm {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) : IsNormalizedWPGFF (rec ρ x) wp :=
  SmallGammaGeodesics.CC.isNormalizedWPGFF_lemma26 wp_norm.1 (x : ℂ) hρ

lemma obs_measurable {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) : Measurable fun h : PlaneField => evenFld Vw (rec ρ x h) :=
  even_measurable.comp (rec_norm hρ x).1.measurable

lemma obs_law {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) : (wp.map fun h : PlaneField => evenFld Vw (rec ρ x h)) = boxLaw := by
  have h : wp.map (rec ρ x) = wp.map id := CircleAvg.map_eq_of_isNormalizedWPGFF (rec_norm hρ x) wp_norm
  have h2 := Measure.map_map (μ := wp) even_measurable (rec_norm hρ x).1.measurable
  rw [h, Measure.map_id] at h2
  exact h2.symm

theorem main_moment {Λ : Fld Vw → ℝ≥0∞} (hΛ : AEMeasurable Λ boxLaw) (hfin : ∀ r : ℝ, 0 < r → ∫⁻ T, Λ T ^ r ∂boxLaw ≠ ⊤)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (c : ℝ) {B p : ℝ} (hB : 0 < B) (hp : 0 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ, ∀ x ∈ enlargedInterval, ∀ l : ℝ, |l| ≤ B →
      ∀ Ψ : PlaneField → ℝ≥0∞, AEMeasurable Ψ pinnedLaw →
        (∀ᵐ h ∂wp, Ψ (P96.T4 h) ≤ (K * ex (c * inc (scale n) x (128 * scale n) x h) *
          Λ (evenFld Vw (rec (128 * scale n) x h))) ^ p) →
        ∫⁻ h, Ψ h ∂gaussianTilt l ((n : ℝ) + 4) x ≤ C := by
  obtain ⟨C₁, hC₁, hT⟩ := tilt_bound hB (by norm_num : (1 : ℝ) ≤ 128)
  have hr : 0 < p * 2 := by linarith
  refine ⟨C₁ * (K ^ (p * 2) * (ex (Real.log 128 * (p * 2 * 2 * c) ^ 2 / 2) ^ (1 / 2 : ℝ) *
    (∫⁻ T, Λ T ^ (p * 2 * 2) ∂boxLaw) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ), ?_, fun n x hx l hl Ψ hΨ hle => ?_⟩
  · refine ENNReal.mul_ne_top hC₁ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hr.le hK) (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ex_ne_top _))
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hfin _ (by linarith))))))
  have hs : 0 < scale n := Real.exp_pos _
  have hρ : 0 < 128 * scale n := by positivity
  have hsρ : scale n < 128 * scale n := by linarith
  have hm := obs_measurable hρ x
  have hΛ' : AEMeasurable Λ (wp.map fun h => evenFld Vw (rec (128 * scale n) x h)) := by rwa [obs_law hρ x]
  have mΛ : AEMeasurable (fun h => Λ (evenFld Vw (rec (128 * scale n) x h))) wp := hΛ'.comp_measurable hm
  have mi := inc_measurable (scale n) x (128 * scale n) x
  have me : Measurable ex := Real.measurable_exp.ennreal_ofReal
  have mE : Measurable fun h => ex (c * inc (scale n) x (128 * scale n) x h) := me.comp (mi.const_mul c)
  have mF : Measurable (Function.uncurry fun (a : ℝ) (t : ℝ≥0∞) => (K * ex (c * a) * t) ^ p) := by
    have h1 : Measurable fun q : ℝ × ℝ≥0∞ => ex (c * q.1) := me.comp (measurable_fst.const_mul c)
    exact ((h1.const_mul K).mul measurable_snd).pow_const p
  refine (hT n x hx l hl Ψ hΨ (fun h => (K * ex (c * inc (scale n) x (128 * scale n) x h) *
    Λ (evenFld Vw (rec (128 * scale n) x h))) ^ p) (((mE.const_mul K).aemeasurable.mul mΛ).pow_const p) hle fun h3 =>
    indep_fun hs hsρ h3 hx hΛ' hm (F := fun a t => (K * ex (c * a) * t) ^ p) mF).trans ?_
  refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num))
  have e1 : ∀ h, ((K * ex (c * inc (scale n) x (128 * scale n) x h) *
      Λ (evenFld Vw (rec (128 * scale n) x h))) ^ p) ^ (2 : ℝ) =
      K ^ (p * 2) * (ex (c * inc (scale n) x (128 * scale n) x h) ^ (p * 2) *
        Λ (evenFld Vw (rec (128 * scale n) x h)) ^ (p * 2)) := fun h => by
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le, mul_assoc]
  refine (lintegral_congr e1).trans_le ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le hK)]
  refine mul_le_mul' le_rfl ((cs (mE.pow_const _).aemeasurable (mΛ.pow_const _)).trans (le_of_eq ?_))
  congr 2
  · have e2 : ∀ h, (ex (c * inc (scale n) x (128 * scale n) x h) ^ (p * 2)) ^ (2 : ℝ) =
        ex (p * 2 * 2 * c * inc (scale n) x (128 * scale n) x h) := fun h => by
      rw [ex_rpow, ex_rpow]; congr 1; ring
    simp only [e2]
    rw [inc_moment hs hρ, var_same hs hsρ.le, mul_div_cancel_right₀ _ hs.ne']
  · simp only [← ENNReal.rpow_mul]
    rw [← obs_law hρ x, lintegral_map' (hΛ'.pow_const _) hm.aemeasurable]

end CriticalFK.P125
