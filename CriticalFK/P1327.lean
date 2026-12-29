import CriticalFK.P1308Plan
import CriticalFK.P1150Weight
import CriticalFK.P1208Harm
import CriticalFK.P1210Green

/-! P1327: the mean of any full record is the prescribed constant on every test which survives in
the random window. Only events of the smaller record of `E` are used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical ENNReal
namespace CriticalFK.P1327
open S10 P801 P1171
open InteractingSLE.GFF (testIncl coe_testIncl)

/-- The variance of a multiple of a test. -/
theorem green_smul {U A : Window} (hU : ZBAdmissible U) (hA : A ≤ U) (a : ℝ) (φ : Test U) :
    greenCov (points A) (a • φ : Test U) (a • φ : Test U) = a ^ 2 * greenCov (points A) φ φ := by
  rw [Lib.N26_1Fin.greenCov_smul_left hU hA, Lib.N26_1Fin.greenCov_comm hU hA,
    Lib.N26_1Fin.greenCov_smul_left hU hA]
  ring

theorem charG_eq (m v : ℝ) :
    charGaussian m v = cis m * ((Real.exp (-(v / 2)) : ℝ) : ℂ) := by
  unfold charGaussian cis
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem norm_cis (a : ℝ) : ‖cis a‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I a

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

variable {Ω : Type} {𝒦 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- One test: the mean is the constant wherever the test survives and its variance is at most `n`. -/
theorem one_level {U : Window} (hU : ZBAdmissible U) {h g : Ω → Fld U} {E : Ω → Window}
    (hr : FullRecord 𝒦 P U h g E) {e : ℝ} (hm : MeanAt P U h E e) (φ : Test U) (n : ℕ) :
    ∀ᵐ ω ∂P.restrict (E ⁻¹' {W | tsupport φ ⊆ points W ∧ greenCov (points W) φ φ ≤ n}),
      g ω φ - ∫ z, e * φ z = 0 := by
  set m : ℝ := ∫ z, e * φ z with hmdef
  set B : Set Window := {W | tsupport φ ⊆ points W ∧ greenCov (points W) φ φ ≤ n} with hB
  have hgreen : Measurable fun W : Window => greenCov (points W) φ φ := P1210.measurable_green φ φ
  have hBm : MeasurableSet B :=
    (MoT.S05M2.meas_sub φ.hasCompactSupport.isCompact).inter
      (measurableSet_le hgreen measurable_const)
  have hEm : Measurable E := hr.om.mono hr.le le_rfl
  have hGK : MeasurableSpace.comap E inferInstance ≤ 𝒦 := hr.om.comap_le
  have hGm : MeasurableSpace.comap E inferInstance ≤ mΩ := hEm.comap_le
  have hS : MeasurableSet[MeasurableSpace.comap E inferInstance] (E ⁻¹' B) := ⟨B, hBm, rfl⟩
  have hv : Measurable[MeasurableSpace.comap E inferInstance]
      fun ω => greenCov (points (E ω)) φ φ := hgreen.comp (comap_measurable E)
  have hgφ : Measurable fun ω => g ω φ :=
    (measurable_distOn_apply φ).comp (hr.gm.mono hr.le le_rfl)
  have h0 : ∀ᵐ ω ∂P, 0 ≤ greenCov (points (E ω)) φ φ := hr.sub.mono fun ω hω =>
    Lib.N26_1Fin.greenCov_nonneg hU hω φ
  refine P1208.zero_of_chars (hgφ.sub_const m) fun a => ?_
  let v : Ω → ℝ := fun ω => a ^ 2 * greenCov (points (E ω)) φ φ
  have hvG : Measurable[MeasurableSpace.comap E inferInstance] v := hv.const_mul _
  have hv0 : ∀ᵐ ω ∂P, 0 ≤ v ω := h0.mono fun ω h => mul_nonneg (sq_nonneg a) h
  let F : Ω → ℂ := fun ω => cis (a * g ω φ) * ((Real.exp (-(v ω / 2)) : ℝ) : ℂ)
  let H : Ω → ℂ := fun ω => cis (a * m) * ((Real.exp (-(v ω / 2)) : ℝ) : ℂ)
  let w : Ω → ℂ := (E ⁻¹' B).indicator fun ω =>
    cis (-(a * m)) * ((Real.exp (v ω / 2 - a ^ 2 * n / 2) : ℝ) : ℂ)
  have hexp : Measurable[MeasurableSpace.comap E inferInstance]
      fun ω => ((Real.exp (-(v ω / 2)) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp (hvG.div_const 2).neg)
  have hexp' : Measurable[MeasurableSpace.comap E inferInstance]
      fun ω => ((Real.exp (v ω / 2 - a ^ 2 * n / 2) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((hvG.div_const 2).sub_const _))
  have hHm : Measurable[MeasurableSpace.comap E inferInstance] H := hexp.const_mul _
  have hwm : Measurable[MeasurableSpace.comap E inferInstance] w :=
    (hexp'.const_mul _).indicator hS
  have hFm : Measurable F :=
    (continuous_cis.measurable.comp (hgφ.const_mul a)).mul (hexp.mono hGm le_rfl)
  have hb : ∀ᵐ ω ∂P, ∀ x : ℝ, ‖cis x * ((Real.exp (-(v ω / 2)) : ℝ) : ℂ)‖ ≤ 1 := by
    filter_upwards [hv0] with ω hω x
    rw [norm_mul, norm_cis, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith
  have hFi : Integrable F P :=
    Integrable.of_bound hFm.aestronglyMeasurable 1 (hb.mono fun ω h => h _)
  have hHi : Integrable H P :=
    Integrable.of_bound (hHm.mono hGm le_rfl).aestronglyMeasurable 1 (hb.mono fun ω h => h _)
  have hw1 : ∀ ω, ‖w ω‖ ≤ 1 := fun ω => by
    by_cases hω : ω ∈ E ⁻¹' B
    · simp only [w, indicator_of_mem hω]
      rw [norm_mul, norm_cis, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have h1 : v ω ≤ a ^ 2 * n := mul_le_mul_of_nonneg_left hω.2 (sq_nonneg a)
      linarith
    · simp only [w, indicator_of_notMem hω, norm_zero, zero_le_one]
  have hchar : ∀ A, MeasurableSet[MeasurableSpace.comap E inferInstance] A → A ⊆ E ⁻¹' B →
      ∫ ω in A, F ω ∂P = ∫ ω in A, H ω ∂P := fun A hA hAB => by
    have h1 := hr.cond A (hGK _ hA) (a • φ)
    have h2 := hm A hA (a • φ) fun ω hω =>
      (closure_mono (Function.support_const_smul_subset a φ)).trans (hAB hω).1
    have h3 := h1.symm.trans h2
    have e1 : ∫ ω in A, charGaussian (g ω (a • φ))
        (greenCov (points (E ω)) (a • φ : Test U) (a • φ : Test U)) ∂P = ∫ ω in A, F ω ∂P := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hr.sub] with ω hω
      show charGaussian _ _ = _
      rw [green_smul hU hω, charG_eq, map_smul, smul_eq_mul]
    have e2 : ∫ ω in A, charGaussian (∫ z, e * (a • φ : Test U) z)
        (greenCov (points (E ω)) (a • φ : Test U) (a • φ : Test U)) ∂P = ∫ ω in A, H ω ∂P := by
      have hma : ∫ z, e * (a • φ : Test U) z = a * m := by
        rw [hmdef, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        show e * (a * φ z) = a * (e * φ z)
        ring
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hr.sub] with ω hω
      show charGaussian _ _ = _
      rw [green_smul hU hω, charG_eq, hma]
    exact e1.symm.trans (h3.trans e2)
  have hW := P1150.weight (P := P) hGm hS hFi hHm.stronglyMeasurable hHi hwm.stronglyMeasurable
    hw1 hchar
  have hc : ((Real.exp (-(a ^ 2 * n / 2)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hx : ∀ ω, ((Real.exp (-(v ω / 2)) : ℝ) : ℂ) *
      ((Real.exp (v ω / 2 - a ^ 2 * n / 2) : ℝ) : ℂ) = ((Real.exp (-(a ^ 2 * n / 2)) : ℝ) : ℂ) :=
    fun ω => by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
  have l1 : ∫ ω in E ⁻¹' B, F ω * w ω ∂P =
      ((Real.exp (-(a ^ 2 * n / 2)) : ℝ) : ℂ) *
        ∫ ω in E ⁻¹' B, cis (a * (g ω φ - m)) ∂P := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (hGm _ hS) fun ω hω => ?_
    simp only [w, F, indicator_of_mem hω]
    rw [← hx ω, show a * (g ω φ - m) = a * g ω φ + -(a * m) by ring, cis_add]
    ring
  have l2 : ∫ ω in E ⁻¹' B, H ω * w ω ∂P =
      ((Real.exp (-(a ^ 2 * n / 2)) : ℝ) : ℂ) * ∫ _ in E ⁻¹' B, (1 : ℂ) ∂P := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (hGm _ hS) fun ω hω => ?_
    have h1 : cis (a * m) * cis (-(a * m)) = 1 := by
      rw [← cis_add, add_neg_cancel]; simp [cis]
    simp only [w, H, indicator_of_mem hω]
    rw [← hx ω, mul_one]
    linear_combination (((Real.exp (-(v ω / 2)) : ℝ) : ℂ) *
      ((Real.exp (v ω / 2 - a ^ 2 * n / 2) : ℝ) : ℂ)) * h1
  exact mul_left_cancel₀ hc (l1.symm.trans (hW.trans l2))

/-- One test: the mean is the constant wherever the test survives. -/
theorem one_test {U : Window} (hU : ZBAdmissible U) {h g : Ω → Fld U} {E : Ω → Window}
    (hr : FullRecord 𝒦 P U h g E) {e : ℝ} (hm : MeanAt P U h E e) (φ : Test U) :
    ∀ᵐ ω ∂P, tsupport φ ⊆ points (E ω) → g ω φ = ∫ z, e * φ z := by
  have hEm : Measurable E := hr.om.mono hr.le le_rfl
  have hBm : ∀ n : ℕ, MeasurableSet
      (E ⁻¹' {W | tsupport φ ⊆ points W ∧ greenCov (points W) φ φ ≤ n}) := fun n =>
    hEm ((MoT.S05M2.meas_sub φ.hasCompactSupport.isCompact).inter
      (measurableSet_le (P1210.measurable_green φ φ) measurable_const))
  filter_upwards [ae_all_iff.2 fun n => (ae_restrict_iff' (hBm n)).1 (one_level hU hr hm φ n)]
    with ω hω hs
  obtain ⟨n, hn⟩ := exists_nat_ge (greenCov (points (E ω)) φ φ)
  exact sub_eq_zero.1 (hω n ⟨hs, hn⟩)

omit mΩ in
/-- Two continuous functionals which agree on the countably many local generators inside `A` agree
on every test inside `A`. -/
theorem eq_of_gen {U A : Window} (M N : Fld U)
    (h : ∀ q, tsupport (Lib.N37_4Fin.lgen U q) ⊆ points A →
      M (Lib.N37_4Fin.lgen U q) = N (Lib.N37_4Fin.lgen U q)) (φ : Test U)
    (hφ : tsupport φ ⊆ points A) : M φ = N φ := by
  obtain ⟨t, h1, h2⟩ := Lib.N4_7Inv.exists_cover φ.hasCompactSupport.isCompact A.isOpen hφ
  set W : Window := Lib.N4_7Inv.bW t ⊓ U with hW
  have hWU : W ≤ U := inf_le_right
  let φ' : Test W := ⟨φ, φ.contDiff, φ.hasCompactSupport,
    fun z hz => ⟨h1 hz, φ.tsupport_subset hz⟩⟩
  have e : testIncl W U φ' = φ := TestFunction.ext fun z => congrFun (coe_testIncl hWU φ') z
  obtain ⟨j, hj⟩ := Lib.N27_1Fin.exists_seq_test φ'
  have lim : ∀ T : Fld U, Tendsto (fun i => T (Lib.N37_4Fin.lgen U (t, j i))) atTop (𝓝 (T φ)) :=
    fun T => by
      rw [← e]
      exact ((T.continuous.comp (testIncl W U).continuous).tendsto φ').comp hj
  refine tendsto_nhds_unique (lim M) ((lim N).congr fun i => (h _ ?_).symm)
  refine Subset.trans ?_ h2
  show tsupport (testIncl W U (distGen W (j i)) : ℂ → ℝ) ⊆ _
  rw [coe_testIncl hWU]
  exact fun z hz => ((distGen W (j i)).tsupport_subset hz).1

/-- **The mean of any full record is the prescribed constant**, for all surviving tests at once. -/
theorem Gap5_of : CriticalFK.P1308.Gap5 := by
  intro U hU Ω mΩ P _ h g E e 𝒦 hr hm
  have hreg : ∀ φ : Test U, regular U (fun _ => e) φ = ∫ z, e * φ z := fun φ =>
    Lib.N25_2.regular_apply (P202.locInt_const _ _) φ
  have key : ∀ᵐ ω ∂P, ∀ q, tsupport (Lib.N37_4Fin.lgen U q) ⊆ points (E ω) →
      g ω (Lib.N37_4Fin.lgen U q) = ∫ z, e * Lib.N37_4Fin.lgen U q z :=
    ae_all_iff.2 fun q => one_test (mΩ := mΩ) hU hr hm _
  filter_upwards [key] with ω hω φ hφ
  rw [← hreg]
  exact eq_of_gen (g ω) (regular U fun _ => e) (fun q hq => (hω q hq).trans (hreg _).symm) φ hφ

#print axioms Gap5_of
end CriticalFK.P1327
