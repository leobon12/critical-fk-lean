import CriticalFK.P57NearBounds

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57
open S31

lemma bounded_product_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {A B : ℝ} (hA : 0 ≤ A) (mf : AEStronglyMeasurable f P) (ig : Integrable g P)
    (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ A) (hg : ∀ ω, 0 ≤ g ω) (hb : (∫ ω, g ω ∂P) ≤ B) :
    (∫ ω, f ω * g ω ∂P) ≤ A * B := by
  have hi := ig.bdd_mul mf (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf ω).1]; exact (hf ω).2)
  calc
    _ ≤ ∫ ω, A * g ω ∂P := integral_mono hi (ig.const_mul A)
      (fun ω => mul_le_mul_of_nonneg_right (hf ω).2 (hg ω))
    _ = A * ∫ ω, g ω ∂P := integral_const_mul _ _
    _ ≤ A * B := mul_le_mul_of_nonneg_left hb hA

lemma density_endpoint_bound {U : Window} {b n T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hnT : n ≤ T) {k : Option ℝ} (hk : KindOK k) (h : Fld U) (x : ℂ) :
    density b n k T h x ≤
      startConstant b * (1 + Real.sqrt T) * Real.exp (2 * T - barrier T / 2) := by
  have hc := startConstant_ge b
  have hcp := (startConstant_pos b).le
  have hs := Real.sqrt_nonneg T
  have he := (Real.exp_pos (2 * T - barrier T / 2)).le
  cases k with
  | some δ =>
    exact (goodDensity_bounds hb hT hnT (hk δ rfl) h x).2.trans
      (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hcp hs]) he)
  | none =>
    exact (goodSHDensity_bounds hb hT hnT h x).2.trans
      (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hc hs]) he)

lemma envelope_product_bound {D M s t u : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hs : 0 ≤ s) (ht : 1 ≤ t) (hsu : s ≤ u) (htu : t ≤ u) :
    (D * (1 + Real.sqrt t) * Real.exp (2 * t - barrier t / 2)) * (M * Real.sqrt s) ≤
      (D * M) * (1 + u) ^ 2 * Real.exp (2 * u - barrier u / 4) := by
  have hu : 1 ≤ u := ht.trans htu
  calc
    _ ≤ (D * (1 + Real.sqrt u) * Real.exp (2 * u - barrier u / 4)) * (M * Real.sqrt u) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (Real.sqrt_le_sqrt htu)) hD)
          (suppression_time_bound ht htu) (Real.exp_pos _).le (by positivity)
      · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsu) hM
    _ = (D * M) * ((1 + Real.sqrt u) * Real.sqrt u) * Real.exp (2 * u - barrier u / 4) := by ring
    _ ≤ _ := by gcongr; exact polynomial_bound hu

lemma pair_bound_at_scale (hG : S31.A1_ExactCovariance) (hA : S31.A2_BrownianSplitting)
    (hM : S31.B0_Measurability) (hH : S31.B1_Harmonic) (hS : S31.B4_Survival)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ : ℝ} (ha : Admissible z r K t₀)
    {b n u T T' : ℝ} (hb : 0 ≤ b) (hn : t₀ ≤ n) (hnu : n ≤ u)
    (hT : n ≤ T) (hT' : n ≤ T') (horder : T ≤ T')
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) (hxy : 2 * Real.exp (-u) ≤ ‖x - y‖)
    {k k' : Option ℝ} (hk : KindOK k) (hk' : KindOK k') :
    (∫ h, density b n k T h x * density b n k' T' h y ∂S01.diskLaw z r) ≤
      (startConstant b * momentConstant b r) * (1 + u) ^ 2 * Real.exp (2 * u - barrier u / 4) := by
  haveI := probability_of_splitting hA ha hx
  have hn1 : 1 ≤ n := ha.2.2.2.1.trans hn
  have hu1 : 1 ≤ u := hn1.trans hnu
  have hn0 : 0 ≤ n := by linarith
  have hT0 := hn0.trans hT
  have hT'0 := hn0.trans hT'
  have hDC := (startConstant_pos b).le
  have hMC := (momentConstant_pos b r).le
  by_cases hshort : T ≤ u
  · have hg := conditional_moment hG hA hM hH hS ha hb hn hT' hk' hy
    rw [← density_moment hA ha hb hn hT' hk' hy] at hg
    have hh := bounded_product_integral_le (by positivity)
      (density_aemeasurable hA ha hn hT k hx).aestronglyMeasurable
      (density_integrable hA ha hb hn hT' hk' hy)
      (fun h => ⟨density_nonneg hb hT0 hT hk h x, density_endpoint_bound hb hT0 hT hk h x⟩)
      (fun h => density_nonneg hb hT'0 hT' hk' h y) hg
    exact hh.trans (envelope_product_bound hDC hMC hn0 (hn1.trans hT) hnu hshort)
  · have huT : u ≤ T := le_of_not_ge hshort
    have huT' := huT.trans horder
    have hu := hn.trans hnu
    have hprod := integral_mono (density_pair_integrable hA ha hb hn hT hT' hx hy hk hk')
      (density_pair_integrable hA ha hb hu huT huT' hx hy hk hk')
      (fun h => mul_le_mul (density_start_mono hb hT0 hnu huT hk h x)
        (density_start_mono hb hT'0 hnu huT' hk' h y)
        (density_nonneg hb hT'0 hT' hk' h y) (density_nonneg hb hT0 huT hk h x))
    rw [factorization_kind hA ha hb hu huT huT' hx hy hxy hk hk'] at hprod
    have hg := conditional_moment hG hA hM hH hS ha hb hu huT' hk' hy
    have hh := bounded_product_integral_le (by positivity)
      (((measurable_cond huT b k).comp (measurable_circle x u)).aestronglyMeasurable)
      (cond_integrable (S01.diskLaw z r) (measurable_circle y u) hb hT'0 huT' hk')
      (fun h => ⟨cond_nonneg hT0 huT hk _, cond_start_bound hM hH hS hb hu1 huT hk _⟩)
      (fun h => cond_nonneg hT'0 huT' hk' _) hg
    exact hprod.trans (hh.trans (envelope_product_bound hDC hMC (by linarith) hu1 le_rfl le_rfl))

lemma separation_identity {x y : ℂ} (hxy : x ≠ y) :
    Real.exp (1 - separationTime x y) = ‖x - y‖ := by
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have he : 1 - separationTime x y = Real.log ‖x - y‖ := by
    unfold separationTime
    rw [one_div, Real.log_inv]
    ring
  rw [he, Real.exp_log hd]

theorem C2_NearPairs_of (hG : CriticalFK.S31.A1_ExactCovariance)
    (hA : CriticalFK.S31.A2_BrownianSplitting) (hM : CriticalFK.S31.B0_Measurability)
    (hH : CriticalFK.S31.B1_Harmonic) (hS : CriticalFK.S31.B4_Survival) :
    CriticalFK.S31.C2_NearPairs := by
  intro z r K t₀ ha b hb
  refine ⟨startConstant b * momentConstant b r, mul_pos (startConstant_pos b) (momentConstant_pos b r),
    1 / 4, by norm_num, 2, ?_⟩
  intro n hn x hx y hy hxy hnear k k' hk hk' T hT T' hT'
  have hn₀ : t₀ ≤ n := by linarith [ha.2.2.2.1]
  have hn1 : 1 ≤ n := ha.2.2.2.1.trans hn₀
  have hnT : n ≤ T := by linarith
  have hnT' : n ≤ T' := by linarith
  have hnu : n ≤ separationTime x y := by
    rw [← separation_identity hxy] at hnear
    have hh := Real.exp_lt_exp.mp hnear
    linarith
  have hu0 : 0 ≤ separationTime x y := by linarith
  have hsep := far_separation (le_of_eq (separation_identity hxy))
  refine ⟨density_pair_integrable hA ha hb.le hn₀ hnT hnT' hx hy hk hk', ?_⟩
  simp only [nearEnvelope, if_neg hxy, max_eq_right hu0]
  rw [show (1 / 4 : ℝ) * barrier (separationTime x y) = barrier (separationTime x y) / 4 by ring]
  rcases le_total T T' with ho | ho
  · exact pair_bound_at_scale hG hA hM hH hS ha hb.le hn₀ hnu hnT hnT' ho hx hy hsep hk hk'
  · have hh := pair_bound_at_scale hG hA hM hH hS ha hb.le hn₀ hnu hnT' hnT ho hy hx
      (by simpa only [norm_sub_rev] using hsep) hk' hk
    simpa only [mul_comm] using hh

end CriticalFK.P57
