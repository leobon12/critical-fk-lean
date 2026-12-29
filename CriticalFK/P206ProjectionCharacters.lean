import CriticalFK.P206MarkedProjection

/-! Finite-window characteristic identities from the marked product law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P206
open S10 Lib LQGMetric InteractingSLE.GFF QuantumZipper

theorem extended_gaussian_character
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U W : Window} {X : Ω → Fld W} (hX : IsZBGFFExtOn U W X P) (φ : Test W) :
    (∫ x, cis (X x φ) ∂P) = charGaussian 0 (greenCov (points U) φ φ) := by
  have hg := hX.gaussian.hasGaussianLaw_eval φ
  have hl := hg.map_eq_gaussianReal
  have hm := hX.centered φ
  have hc := hX.covariance_eq' φ φ
  have hv := covariance_self hg.aemeasurable
  have hn : 0 ≤ greenCov (points U) φ φ := by
    change 0 ≤ zeroGFFTestCov U φ φ
    rw [← hc, hv]
    exact variance_nonneg _ _
  have hh := congrArg (fun μ : Measure ℝ => charFun μ 1) hl
  rw [charFun_apply_real, integral_map hg.aemeasurable (by fun_prop),
    charFun_gaussianReal] at hh
  simp only [one_mul, hm, ← hv, hc, Complex.ofReal_zero, mul_zero, zero_sub] at hh
  rw [show ((zeroGFFTestCov U φ φ).toNNReal : ℝ) = greenCov (points U) φ φ from
    Real.coe_toNNReal _ hn] at hh
  unfold charGaussian
  simp only [Complex.ofReal_zero, mul_zero, zero_sub]
  simpa [cis, mul_comm] using hh

/-- Restriction by the retained coordinate preserves the independent noise. -/
theorem product_readout_restrict
    {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
    {M : Measure Ω} {R : Ω → Y} {N : Ω → Z}
    (hR : AEMeasurable R M) (hN : AEMeasurable N M)
    {ν : Measure Y} [SFinite ν] {Q : Measure Z} [SFinite Q]
    (hj : M.map (fun x => (R x, N x)) = ν.prod Q)
    {E : Set Y} (hE : MeasurableSet E) :
    (M.restrict (R ⁻¹' E)).map (fun x => (R x, N x)) = (ν.restrict E).prod Q := by
  have he : (fun x => (R x, N x)) ⁻¹' (E ×ˢ univ) = R ⁻¹' E := by
    ext x
    simp
  rw [← he, ← Measure.restrict_map_of_aemeasurable (hR.prodMk hN)
    (hE.prod MeasurableSet.univ), hj, ← Measure.prod_restrict, Measure.restrict_univ]

/-- This identity is valid on every finite window of the retained coordinate.
Neither the full source nor the retained-coordinate measure must be finite. -/
theorem product_readout_character
    {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
    {M : Measure Ω} {R : Ω → Y} {N : Ω → Z}
    (hR : AEMeasurable R M) (hN : AEMeasurable N M)
    {ν : Measure Y} [SFinite ν] {Q : Measure Z} [IsProbabilityMeasure Q]
    (hj : M.map (fun x => (R x, N x)) = ν.prod Q)
    {E : Set Y} (hE : MeasurableSet E) (hfin : M (R ⁻¹' E) < ∞)
    (a : Y → ℝ) (ha : Measurable a) (b : Z → ℝ) (hb : Measurable b)
    (v : ℝ) (hv : (∫ z, cis (b z) ∂Q) = charGaussian 0 v) :
    (∫ x in R ⁻¹' E, cis (a (R x) + b (N x)) ∂M) =
      ∫ x in R ⁻¹' E, charGaussian (a (R x)) v ∂M := by
  have hm : ν E = M (R ⁻¹' E) := by
    have hh := congrArg (fun μ : Measure (Y × Z) => μ (E ×ˢ univ)) hj
    rw [Measure.map_apply_of_aemeasurable (hR.prodMk hN) (hE.prod MeasurableSet.univ),
      Measure.prod_prod, measure_univ, mul_one] at hh
    have he : (fun x => (R x, N x)) ⁻¹' (E ×ˢ univ) = R ⁻¹' E := by
      ext x
      simp
    rw [he] at hh
    exact hh.symm
  let : IsFiniteMeasure (ν.restrict E) :=
    ⟨by simpa only [Measure.restrict_apply_univ, hm] using hfin⟩
  have hr := product_readout_restrict hR hN hj hE
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hf : Measurable (fun y : Y × Z => cis (a y.1 + b y.2)) :=
    hcis.measurable.comp ((ha.comp measurable_fst).add (hb.comp measurable_snd))
  have hi : Integrable (fun y : Y × Z => cis (a y.1 + b y.2)) ((ν.restrict E).prod Q) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall fun _ => by
      unfold cis
      rw [Complex.norm_exp_ofReal_mul_I])
  have hg : Measurable (fun y : Y × Z => charGaussian (a y.1) v) :=
    (by unfold charGaussian; fun_prop : Continuous (fun t : ℝ => charGaussian t v)).measurable.comp
      (ha.comp measurable_fst)
  have hc (t : ℝ) : cis t * charGaussian 0 v = charGaussian t v := by
    unfold cis charGaussian
    rw [← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_sub]
    ring
  calc
    _ = ∫ y, cis (a y.1 + b y.2)
        ∂(M.restrict (R ⁻¹' E)).map (fun x => (R x, N x)) :=
      (integral_map (hR.prodMk hN).restrict hf.aestronglyMeasurable).symm
    _ = ∫ y, cis (a y.1 + b y.2) ∂(ν.restrict E).prod Q := by rw [hr]
    _ = ∫ y, charGaussian (a y) v ∂ν.restrict E := by
      rw [integral_prod _ hi]
      apply integral_congr_ae
      exact .of_forall fun y => by simp_rw [N21_2.cis_add, integral_const_mul, hv, hc]
    _ = ∫ y : Y × Z, charGaussian (a y.1) v ∂(ν.restrict E).prod Q := by
      rw [integral_prod]
      · simp
      · apply Integrable.of_bound hg.aestronglyMeasurable (Real.exp (-v / 2))
        exact .of_forall fun _ => (N21_3.norm_charGaussian_cm _ _).le
    _ = _ := by
      rw [← hr, integral_map (hR.prodMk hN).restrict hg.aestronglyMeasurable]

end CriticalFK.P206
