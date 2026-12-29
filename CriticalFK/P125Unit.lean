import CriticalFK.P125Pair
import CriticalFK.P125Costs
import CriticalFK.P125Tilt

/-! P125. All moments of the crossing costs of the local proxy of the even field in the fixed box. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric LQGMetric.MetricGeometry IGBlueprint MoT MoT.S03F1
open scoped ENNReal Classical

namespace CriticalFK.P125

lemma env_rpow (k : ℝ) (f : C(ℂ, ℝ)) {p : ℝ} (hp : 0 < p) : env k f ^ p = env (p * k) f := by
  unfold env
  have h := (ENNReal.orderIsoRpow p hp).map_iSup fun z => ENNReal.ofReal (Real.exp (k * |f z|))
  simp only [ENNReal.orderIsoRpow_apply] at h
  rw [h]
  refine iSup_congr fun z => ?_
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  congr 2; ring

lemma env_ne_zero (k : ℝ) (f : C(ℂ, ℝ)) : env k f ≠ 0 := fun h =>
  (ENNReal.ofReal_pos.2 (Real.exp_pos (k * |f 0|))).ne' (le_antisymm ((env_ge k f 0).trans h.le) zero_le)

lemma setCost_le {D D' : ℂ → ℂ → ℝ≥0∞} {c : ℝ≥0∞} (h0 : c ≠ 0) (hc : c ≠ ⊤) {U A B : Set ℂ}
    (h : ∀ p : S06.InteriorPath U, S06.length D p.1 0 1 ≤ c * S06.length D' p.1 0 1) :
    S06.setCost D U A B ≤ c * S06.setCost D' U A B := by
  unfold S06.setCost
  rw [ENNReal.mul_iInf_of_ne h0 hc]
  refine iInf_mono fun p => ?_
  rw [ENNReal.mul_iInf_of_ne h0 hc]
  refine iInf_mono fun h1 => ?_
  rw [ENNReal.mul_iInf_of_ne h0 hc]
  exact iInf_mono fun h2 => h p

lemma aff_one_image (S : Set ℂ) : aff 1 0 '' S = S := by
  have : aff 1 0 = id := funext fun w => by simp [aff]
  rw [this, image_id]

theorem unit_moments (hD : S06.D4_6_proxy_repaired) {U A B : Set ℂ} (hg : Good U A B) (hUV : U ⊆ points Vw)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ h, S06.setCost (S06.localProxy Vw (evenFld Vw h)) U A B ^ p ∂wp ≠ ⊤ ∧
      ∫⁻ h, S06.setCost (S06.localProxy Vw (evenFld Vw h)) U A B ^ (-p) ∂wp ≠ ⊤ := by
  have hsb : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  obtain ⟨q, hq, q₁, hn, f, hf, hmom, hae⟩ := box_couple hD wp wp_norm
  have hξ := hD.2.2.2.2.1
  have hm : Measurable S06.proxy := hD.1.1.measurable
  obtain ⟨C, hC, hX⟩ := set_moments hD hg.oU hg.cU hg.kA hg.kB hg.cA hg.cB hg.sA hg.sB hg.dj hg.nA hg.nB
    (show 0 < 2 * p by linarith)
  obtain ⟨m1, m2⟩ := hX q Prod.snd hn 0 1 one_pos
  have hnr : ∀ᵐ ω ∂q, ENNReal.ofReal (nrm (Prod.snd ω : PlaneField) 1 0) = 1 := by
    filter_upwards [hn.2] with ω h
    rw [nrm, h]; simp
  let S := fun ω : PlaneField × PlaneField => S06.setCost (ext (S06.proxy ω.2)) U A B
  let T := fun ω : PlaneField × PlaneField => S06.setCost (S06.localProxy Vw (evenFld Vw ω.1)) U A B
  have mS : AEMeasurable S q := aem_setCost_ext (hm.comp measurable_snd) hg.oU hg.kA.measurableSet hg.kB.measurableSet
  have bS : ∀ r : ℝ, (r = 2 * p ∨ r = -(2 * p)) → ∫⁻ ω, S ω ^ r ∂q ≤ ENNReal.ofReal C := by
    rintro r (rfl | rfl)
    · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) m1
      filter_upwards [hnr] with ω h
      rw [h, div_one, aff_one_image, aff_one_image, aff_one_image]
    · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) m2
      filter_upwards [hnr] with ω h
      rw [h, div_one, aff_one_image, aff_one_image, aff_one_image]
  have mE : AEMeasurable (fun ω => env S06.xi0 (f ω)) q := ((env_measurable _).comp hf).aemeasurable
  have hfin : ∀ᵐ ω ∂q, env S06.xi0 (f ω) < ⊤ := ae_lt_top ((env_measurable _).comp hf) (hmom _ hξ)
  have two : ∀ᵐ ω ∂q, T ω ≤ env S06.xi0 (f ω) * S ω ∧ S ω ≤ env S06.xi0 (f ω) * T ω := by
    filter_upwards [hae, hfin] with ω ⟨_, h1, h2⟩ h3
    simp only [id_eq] at h1
    constructor
    · refine setCost_le (env_ne_zero _ _) h3.ne fun p => ?_
      rw [h1 ⟨p.1, fun t ht => hUV (p.2 t ht)⟩, length_ext]
      exact (h2 p.1).1
    · refine setCost_le (env_ne_zero _ _) h3.ne fun p => ?_
      rw [h1 ⟨p.1, fun t ht => hUV (p.2 t ht)⟩, length_ext]
      exact (h2 p.1).2
  have fin : ∀ r : ℝ, (r = 2 * p ∨ r = -(2 * p)) →
      ∫⁻ ω, env S06.xi0 (f ω) ^ p * S ω ^ (r / 2) ∂q ≠ ⊤ := fun r hr => by
    refine ((cs (mE.pow_const p) (mS.pow_const (r / 2))).trans_lt (ENNReal.mul_lt_top ?_ ?_)).ne
    · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      simp only [← ENNReal.rpow_mul]
      rw [show (fun ω => env S06.xi0 (f ω) ^ (p * 2)) = fun ω => env (p * 2 * S06.xi0) (f ω) from
        funext fun ω => env_rpow _ _ (by linarith)]
      exact hmom _ (by positivity)
    · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_)
      simp only [← ENNReal.rpow_mul, div_mul_cancel₀ r (two_ne_zero)]
      exact bS r hr
  have push : ∀ g : PlaneField → ℝ≥0∞, ∫⁻ h, g h ∂wp ≤ ∫⁻ ω, g ω.1 ∂q := fun g => by
    rw [← q₁]; exact lintegral_map_le g measurable_fst.aemeasurable
  constructor
  · refine ne_top_of_le_ne_top (fin _ (.inl rfl)) ((push _).trans (lintegral_mono_ae ?_))
    filter_upwards [two] with ω h
    rw [mul_div_cancel_left₀ p two_ne_zero, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact ENNReal.rpow_le_rpow h.1 hp.le
  · refine ne_top_of_le_ne_top (fin _ (.inr rfl)) ((push _).trans (lintegral_mono_ae ?_))
    filter_upwards [two, hfin] with ω h h3
    rw [neg_div, mul_div_cancel_left₀ p two_ne_zero, ENNReal.rpow_neg, ENNReal.rpow_neg, ← ENNReal.inv_rpow,
      ← ENNReal.inv_rpow, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    refine ENNReal.rpow_le_rpow ?_ hp.le
    rw [← ENNReal.inv_le_inv, inv_inv, ENNReal.mul_inv (.inl (env_ne_zero _ _)) (.inl h3.ne), inv_inv]
    rw [ENNReal.inv_mul_le_iff (env_ne_zero _ _) h3.ne]
    exact h.2

end CriticalFK.P125
