import CriticalFK.P794Rect

/-! P794: Gap5 of P617. A single positive weight makes the two measures on the pairs finite, so that
rectangles determine them; then the weight is removed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P794
open S49

/-- The positive weight. -/
def wt (ρ : ℝ → ℝ≥0) (y : Core × Core) : ℝ≥0∞ := ρ (per y.1) * (q y.1 * q y.2)

theorem wt_meas {ρ : ℝ → ℝ≥0} (hρ : Measurable ρ) : Measurable (wt ρ) :=
  (hρ.coe_nnreal_ennreal.comp (per_meas.comp measurable_fst)).mul
    ((q_meas.comp measurable_fst).mul (q_meas.comp measurable_snd))

theorem wt_cancel {ρ : ℝ → ℝ≥0} (h0 : ∀ l, 0 < ρ l) (G : Core × Core → ℝ≥0∞) {y : Core × Core}
    (h1 : 0 < per y.1) (h2 : 0 < per y.2) (m1 : mass 2 y.1.1 < ⊤) (m2 : mass 2 y.2.1 < ⊤) :
    wt ρ y * (G y / wt ρ y) = G y := by
  obtain ⟨a0, a1⟩ := q_pos h1 m1
  obtain ⟨b0, b1⟩ := q_pos h2 m2
  exact ENNReal.mul_div_cancel
    (mul_ne_zero (ENNReal.coe_ne_zero.2 (h0 _).ne') (mul_ne_zero a0 b0))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top a1 b1))

/-- The weighted law of the two sides. -/
def mu (J : Measure (Rec deletedPlane)) (ρ : ℝ → ℝ≥0) : Measure (Core × Core) :=
  (J.map fun r => (r.rim.core, r.core)).withDensity (wt ρ)

/-- The weighted mixture of products. -/
def nu (κ : Measure ℝ) (ρ : ℝ → ℝ≥0) : Measure (Core × Core) :=
  (κ.withDensity fun l => ρ l).bind (P ×ₖ P)

theorem mu_int (J : Measure (Rec deletedPlane)) {ρ : ℝ → ℝ≥0} (hρ : Measurable ρ)
    {E : Core × Core → ℝ≥0∞} (hE : Measurable E) :
    ∫⁻ y, E y ∂mu J ρ = ∫⁻ r, wt ρ (r.rim.core, r.core) * E (r.rim.core, r.core) ∂J :=
  (lintegral_withDensity_eq_lintegral_mul _ (wt_meas hρ) hE).trans
    (lintegral_map ((wt_meas hρ).mul hE) (A_meas.prodMk B_meas))

theorem nu_int (κ : Measure ℝ) {ρ : ℝ → ℝ≥0} (hρ : Measurable ρ)
    {E : Core × Core → ℝ≥0∞} (hE : Measurable E) :
    ∫⁻ y, E y ∂nu κ ρ = ∫⁻ l, ρ l * ∫⁻ y, E y ∂(tilt l).prod (tilt l) ∂κ := by
  have h1 : ∫⁻ y, E y ∂nu κ ρ = ∫⁻ l, ∫⁻ y, E y ∂(P ×ₖ P) l ∂κ.withDensity fun l => ρ l :=
    Measure.lintegral_bind (P ×ₖ P).measurable.aemeasurable hE.aemeasurable
  have h2 : Measurable fun l => ∫⁻ y, E y ∂(P ×ₖ P) l := hE.lintegral_kernel
  refine (h1.trans (lintegral_withDensity_eq_lintegral_mul κ hρ.coe_nnreal_ennreal h2)).trans ?_
  refine lintegral_congr fun l => ?_
  rw [Pi.mul_apply, Kernel.prod_apply, P_apply]

theorem nu_rect (κ : Measure ℝ) {ρ : ℝ → ℝ≥0} (hρ : Measurable ρ) {S T : Set Core}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    nu κ ρ (S ×ˢ T) = ∫⁻ l, K (T.indicator q) l *
      K (fun I => (ρ (per I) : ℝ≥0∞) * S.indicator q I) l ∂κ := by
  have hST := hS.prod hT
  rw [← lintegral_indicator_one hST, nu_int κ hρ (measurable_one.indicator hST)]
  refine lintegral_congr fun l => ?_
  have hft : SFinite (tilt l) := by rw [← P_apply]; infer_instance
  rw [lintegral_indicator_one hST, Measure.prod_prod, tilt_apply _ hS, tilt_apply _ hT,
    K_mul (fun l => (ρ l : ℝ≥0∞)) (q_meas.indicator hS)]
  ring

theorem mu_rect (J : Measure (Rec deletedPlane)) {ρ : ℝ → ℝ≥0} (hρ : Measurable ρ) {S T : Set Core}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    mu J ρ (S ×ˢ T) = ∫⁻ r, ((ρ (per r.rim.core) : ℝ≥0∞) * S.indicator q r.rim.core) *
      T.indicator q r.core ∂J := by
  have hST := hS.prod hT
  rw [← lintegral_indicator_one hST, mu_int J hρ (measurable_one.indicator hST)]
  refine lintegral_congr fun r => ?_
  by_cases h1 : r.rim.core ∈ S <;> by_cases h2 : r.core ∈ T <;>
    simp [wt, h1, h2, mul_assoc]

theorem nu_eq_mu (hI : S49.E3_inversion) {J : Measure (Rec deletedPlane)} (H : SphereCut J)
    (hG : ∀ᵐ r ∂J, Good r) (hF : InsideFree J) {ρ : ℝ → ℝ≥0} (hρ : Measurable ρ)
    (hfin : ∫⁻ l, ρ l ∂P617.perimeterMix J ≠ ⊤) :
    nu (P617.perimeterMix J) ρ = mu J ρ := by
  have := isFiniteMeasure_withDensity hfin
  have : IsFiniteMeasure (nu (P617.perimeterMix J) ρ) := by unfold nu; infer_instance
  refine Measure.ext_prod fun {S T} hS hT => ?_
  have hfm : Measurable fun I => (ρ (per I) : ℝ≥0∞) * S.indicator q I :=
    (hρ.coe_nnreal_ennreal.comp per_meas).mul (q_meas.indicator hS)
  exact (nu_rect _ hρ hS hT).trans
    ((rect hI H hG hF hfm (q_meas.indicator hT)).symm.trans (mu_rect J hρ hS hT).symm)

/-- Remove the weight on the side of the free disks. -/
theorem fiber {ρ : ℝ → ℝ≥0} (h0 : ∀ l, 0 < ρ l) (hρ : Measurable ρ) {G : Core × Core → ℝ≥0∞}
    (hGm : Measurable G) {l : ℝ} (hl : 0 < l) :
    ρ l * ∫⁻ y, G y / wt ρ y ∂(tilt l).prod (tilt l) = ∫⁻ y, G y ∂(coreLaw l).prod (coreLaw l) := by
  have := core_sfinite hl
  have hE : Measurable fun y => G y / wt ρ y := hGm.div (wt_meas hρ)
  have h1 : ∀ᵐ I ∂coreLaw l, per I = l ∧ mass 2 I.1 < ⊤ := (core_per hl).and (P616.core_finite hl)
  have hqq : Measurable fun y : Core × Core => q y.1 * q y.2 :=
    (q_meas.comp measurable_fst).mul (q_meas.comp measurable_snd)
  have ht : tilt l = (coreLaw l).withDensity q := by simp only [tilt, hl, ite_true]
  rw [ht, prod_withDensity q_meas q_meas, lintegral_withDensity_eq_lintegral_mul _ hqq hE,
    ← lintegral_const_mul _ (hqq.mul hE)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae h1] with y ha hb
  refine Eq.trans ?_ (wt_cancel h0 G (ha.1.symm ▸ hl) (hb.1.symm ▸ hl) ha.2 hb.2)
  simp only [Pi.mul_apply, wt, ha.1, mul_assoc]

theorem left_side {J : Measure (Rec deletedPlane)} (hG : ∀ᵐ r ∂J, Good r) {ρ : ℝ → ℝ≥0}
    (h0 : ∀ l, 0 < ρ l) (hρ : Measurable ρ) {G : Core × Core → ℝ≥0∞} (hGm : Measurable G) :
    ∫⁻ y, G y / wt ρ y ∂mu J ρ = ∫⁻ r, G (r.rim.core, r.core) ∂J := by
  refine (mu_int J hρ (hGm.div (wt_meas hρ))).trans (lintegral_congr_ae ?_)
  filter_upwards [hG] with r hr
  exact wt_cancel h0 G (y := (r.rim.core, r.core)) (lt_of_lt_of_eq hr.2.1 hr.1.symm)
    hr.2.1 hr.2.2.1 hr.2.2.2

theorem right_side {κ : Measure ℝ} (hκ : κ (Iic 0) = 0) {ρ : ℝ → ℝ≥0}
    (h0 : ∀ l, 0 < ρ l) (hρ : Measurable ρ) {G : Core × Core → ℝ≥0∞} (hGm : Measurable G) :
    ∫⁻ y, G y / wt ρ y ∂nu κ ρ = ∫⁻ l, (∫⁻ y, G y ∂(coreLaw l).prod (coreLaw l)) ∂κ := by
  refine (nu_int κ hρ (hGm.div (wt_meas hρ))).trans (lintegral_congr_ae ?_)
  have hpos : ∀ᵐ l ∂κ, l ∉ Iic (0 : ℝ) := measure_eq_zero_iff_ae_notMem.1 hκ
  filter_upwards [hpos] with l hl
  exact fiber h0 hρ hGm (not_le.1 hl)

theorem pair (hI : S49.E3_inversion) (hA : S49.E3_area) {J : Measure (Rec deletedPlane)}
    (H : SphereCut J) (hF : InsideFree J) (hκ : P617.PositiveLocallyFinite (P617.perimeterMix J))
    {G : Core × Core → ℝ≥0∞} (hGm : Measurable G) :
    ∫⁻ r, G (r.rim.core, r.core) ∂J =
      ∫⁻ l, (∫⁻ y, G y ∂(coreLaw l).prod (coreLaw l)) ∂P617.perimeterMix J := by
  have hG := ae_good hA H
  have hs : SigmaFinite (P617.perimeterMix J) := mix_sigmaFinite hκ
  obtain ⟨ρ, h0, hρ, hfin⟩ := exists_pos_lintegral_lt_of_sigmaFinite (P617.perimeterMix J)
    (one_ne_zero (α := ℝ≥0∞))
  have e := nu_eq_mu hI H hG hF hρ (hfin.trans ENNReal.one_lt_top).ne
  have l := left_side hG h0 hρ hGm
  have r := right_side hκ.2.1 h0 hρ hGm
  rw [e] at r
  exact l.symm.trans r

theorem Gap5_of : CriticalFK.P617.Gap5 :=
  fun hI hA _ _ _ H hF hκ _ hGm => pair hI hA H hF hκ hGm

#print axioms Gap5_of
end CriticalFK.P794
