import InteractingSLE.GFF.LocalSets.GermZeroOne
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N33_2_Cores
import LQGMetric.Field.ZeroBoundaryAffine

/-! P201: the Green variance of a test on open subsets of a bounded window, by duality:
`G_W(φ,φ)` is the supremum of `2 ∫ f φ - E(f)` over smooth `f` with compact support in `W`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt
  LQGMetric.MarkovGauss LQGMetric.MarkovHarm QuantumZipper.GermZeroOne InteractingSLE.GFF
open scoped RealInnerProductSpace ENNReal

namespace CriticalFK.P201

/-- The variance of the test `φ` for the Dirichlet field on `W`. -/
def gv {U : Window} (W : Set ℂ) (φ : Test U) : ℝ := greenCov W φ φ

/-- Poincaré's inequality in a bounded window. -/
theorem poincare {U : Set ℂ} (hU : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ zeroSpace U, ∫ z, f z ^ 2 ≤ C * dirichletEnergyOn U f := by
  obtain ⟨R, hR0, hR⟩ := hU.subset_ball_lt 0 0
  set b : ℂ := ((2 * R : ℝ) : ℂ) with hb
  have hbn : ‖b‖ = 2 * R := by rw [hb, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨(2 * R) ^ 2 * (2 * Real.pi), by positivity, fun f hf => ?_⟩
  have h0 : ∀ z, f z ≠ 0 → ‖z‖ < R := fun z hz => by
    have := hR (hf.2.2 (subset_tsupport f hz)); simpa using this
  have h1 := Lib.N25_2.integral_sq_translate_le (hf.1.of_le (by exact_mod_cast le_top)) hf.2.1 0 b
  have hE : ∫ z, ‖fderiv ℝ f z‖ ^ 2 = (2 * Real.pi) * dirichletEnergyOn U f := by
    have : dirichletEnergyOn U f = (2 * Real.pi)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
      unfold dirichletEnergyOn; congr 1
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have h0 : f =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) :=
        notMem_tsupport_iff_eventuallyEq.1 fun hts => hz (hf.2.2 hts)
      rw [h0.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
    rw [this]; field_simp
  rw [zero_sub, norm_neg, hbn, hE] at h1
  have hc : Continuous f := hf.1.continuous
  have hcs : HasCompactSupport fun u => (f (u + 0) - f (u + b)) ^ 2 := by
    have a1 : HasCompactSupport fun u => f (u + 0) := by simpa using hf.2.1
    have a2 : HasCompactSupport fun u => f (u + b) :=
      hf.2.1.comp_homeomorph (Homeomorph.addRight b)
    exact (a1.sub a2).comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have hcs' : HasCompactSupport fun u => f u ^ 2 :=
    hf.2.1.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  refine le_trans (integral_mono ((hc.pow 2).integrable_of_hasCompactSupport hcs')
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) hcs) fun u => ?_) (h1.trans_eq (by ring))
  show f u ^ 2 ≤ (f (u + 0) - f (u + b)) ^ 2
  rw [add_zero]
  by_cases hu : f u = 0
  · rw [hu]; nlinarith [sq_nonneg (f (u + b))]
  · have : f (u + b) = 0 := by
      by_contra h
      have a1 := h0 _ hu
      have a2 := h0 _ h
      have : ‖b‖ ≤ ‖u + b‖ + ‖u‖ := by simpa using norm_sub_le (u + b) u
      linarith
    rw [this, sub_zero]

theorem energy_zero_fun (W : Set ℂ) : dirichletEnergyOn W 0 = 0 := by simp [dirichletEnergyOn]

theorem zero_mem_zs (W : Set ℂ) : (0 : ℂ → ℝ) ∈ zeroSpace W := (isDNSpace_zeroSpace W).zero_mem

theorem energy_nonneg (W : Set ℂ) (f : ℂ → ℝ) : 0 ≤ dirichletEnergyOn W f := by
  unfold dirichletEnergyOn
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

theorem energy_sub {W W' : Set ℂ} (h : W ⊆ W') {f : ℂ → ℝ} (hf : f ∈ zeroSpace W) :
    dirichletEnergyOn W' f = dirichletEnergyOn W f := by
  rw [energy_eq_of_tsupport_subset hf.2.2,
    energy_eq_of_tsupport_subset (hf.2.2.trans h)]

theorem zs_mono {W W' : Set ℂ} (h : W ⊆ W') {f : ℂ → ℝ} (hf : f ∈ zeroSpace W) :
    f ∈ zeroSpace W' := ⟨hf.1, hf.2.1, hf.2.2.trans h⟩

theorem energy_smul (W : Set ℂ) {f : ℂ → ℝ} (hf : f ∈ zeroSpace W) (s : ℝ) :
    dirichletEnergyOn W (s • f) = s ^ 2 * dirichletEnergyOn W f := by
  unfold dirichletEnergyOn
  rw [mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hd : DifferentiableAt ℝ f z := hf.1.contDiffAt.differentiableAt (by simp)
  have h1 : fderiv ℝ (s • f) z = s • fderiv ℝ f z := (hd.hasFDerivAt.const_smul s).fderiv
  show ‖fderiv ℝ (s • f) z‖ ^ 2 = s ^ 2 * ‖fderiv ℝ f z‖ ^ 2
  rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

namespace Adm
variable {U : Window} (hU : ZBAdmissible U)
include hU

/-- The variance as a Riesz vector. -/
theorem gv_riesz {W : Window} (hW : W ≤ U) (φ : Test U) :
    ∃ v : gradClosure (W : Set ℂ) (zeroSpace W), gv (W : Set ℂ) φ = ‖(v : GradSpace (W : Set ℂ))‖ ^ 2 ∧
      ∀ f ∈ zeroSpace (W : Set ℂ),
        ⟪(v : GradSpace (W : Set ℂ)), gradFeat (W : Set ℂ) f⟫ = ∫ z, f z * φ z := by
  refine ⟨⟨rieszFun W ((W : Set ℂ).indicator φ), rieszFun_mem W _⟩, ?_, fun f hf => ?_⟩
  · show zeroGFFTestCov (W : Set ℂ) φ φ = _
    rw [← InteractingSLE.GFF.zeroGFFTestCov_indicator W φ.continuous φ.hasCompactSupport
      φ.continuous φ.hasCompactSupport, zeroGFFTestCov_indicator_eq_inner hU hW,
      real_inner_self_eq_norm_sq]
  · have hDN := isDNSpace_zeroSpace (W : Set ℂ)
    have hV := W.isOpen.measurableSet
    have hfin : IsFiniteMeasure (testMeasPos (φ : ℂ → ℝ)) := (hU φ).1.1
    have hfin' : IsFiniteMeasure (testMeasNeg (φ : ℂ → ℝ)) := (hU φ).2.1
    have hfU : f ∈ zeroSpace (U : Set ℂ) := zs_mono hW hf
    by_cases hpos : ∃ g ∈ zeroSpace (W : Set ℂ), 0 < dirichletEnergyOn W g
    · have hres : ∀ μ : Measure ℂ, ∫ x, f x ∂(μ.restrict W) = ∫ x, f x ∂μ := fun μ =>
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
          image_eq_zero_of_notMem_tsupport fun h' => hx (hf.2.2 h')
      show ⟪rieszFun W ((W : Set ℂ).indicator φ), _⟫ = _
      rw [rieszFun, inner_sub_left,
        pair_rieszVec hDN (isAdmissibleDual_testMeasPos_indicator hU hW φ) hpos f hf,
        pair_rieszVec hDN (isAdmissibleDual_testMeasNeg_indicator hU hW φ) hpos f hf,
        testMeasPos_indicator hV, testMeasNeg_indicator hV, hres, hres,
        integral_mul_test_eq φ hfU]
    · have hv : rieszFun W ((W : Set ℂ).indicator φ) = 0 :=
        eq_zero_of_mem_gradClosure_of_nopos hDN hpos (rieszFun_mem W _)
      show ⟪rieszFun W ((W : Set ℂ).indicator φ), _⟫ = _
      rw [hv, inner_zero_left]
      obtain ⟨C, hC, hP⟩ := poincare (U := (W : Set ℂ) ∩ Metric.thickening 1 (tsupport f))
        (hf.2.1.isCompact.isBounded.thickening.subset inter_subset_right)
      have hfT : f ∈ zeroSpace ((W : Set ℂ) ∩ Metric.thickening 1 (tsupport f)) :=
        ⟨hf.1, hf.2.1, subset_inter hf.2.2 (Metric.self_subset_thickening one_pos _)⟩
      have he : dirichletEnergyOn (W : Set ℂ) f = 0 :=
        le_antisymm (not_lt.1 fun h => hpos ⟨f, hf, h⟩) (energy_nonneg _ _)
      have h1 := hP f hfT
      rw [energy_sub inter_subset_left hfT] at he
      rw [he, mul_zero] at h1
      have hcs' : HasCompactSupport fun u => f u ^ 2 :=
        hf.2.1.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
      have hc : Continuous fun u => f u ^ 2 := hf.1.continuous.pow 2
      have h2 : (fun z => f z ^ 2) = fun _ => 0 := by
        have h3 := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (f z))
          (hc.integrable_of_hasCompactSupport hcs')).1 (le_antisymm h1 (integral_nonneg fun _ => sq_nonneg _))
        exact (hc.ae_eq_iff_eq volume continuous_const).1 h3
      have h3 : ∀ z, f z = 0 := fun z => by simpa using congrFun h2 z
      simp [h3]

/-- **Duality, upper bound.** -/
theorem dual_le {W : Window} (hW : W ≤ U) (φ : Test U) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (W : Set ℂ)) :
    2 * ∫ z, f z * φ z ≤ dirichletEnergyOn W f + gv (W : Set ℂ) φ := by
  obtain ⟨v, h1, h2⟩ := gv_riesz hU hW φ
  have hDN := isDNSpace_zeroSpace (W : Set ℂ)
  rw [← h2 f hf, h1, ← norm_gradFeat_sq (hDN.smooth _ hf) (hDN.energy _ hf)]
  have := norm_sub_sq_real (v : GradSpace (W : Set ℂ)) (gradFeat (W : Set ℂ) f)
  nlinarith [sq_nonneg ‖(v : GradSpace (W : Set ℂ)) - gradFeat (W : Set ℂ) f‖]

/-- **Duality, approximation.** -/
theorem dual_ge {W : Window} (hW : W ≤ U) (φ : Test U) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ zeroSpace (W : Set ℂ), gv (W : Set ℂ) φ - ε ≤ 2 * (∫ z, f z * φ z) - dirichletEnergyOn W f := by
  obtain ⟨v, h1, h2⟩ := gv_riesz hU hW φ
  have hDN := isDNSpace_zeroSpace (W : Set ℂ)
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.1 (denseRange_gradLin W) v (√ε) (Real.sqrt_pos.2 hε)
  refine ⟨g.1, g.2, ?_⟩
  rw [← h2 g.1 g.2, h1, ← norm_gradFeat_sq (hDN.smooth _ g.2) (hDN.energy _ g.2)]
  have h3 := norm_sub_sq_real (v : GradSpace (W : Set ℂ)) (gradFeat (W : Set ℂ) g.1)
  have h4 : ‖(v : GradSpace (W : Set ℂ)) - gradFeat (W : Set ℂ) g.1‖ < √ε := by
    rw [← dist_eq_norm]; exact hg
  have h5 : ‖(v : GradSpace (W : Set ℂ)) - gradFeat (W : Set ℂ) g.1‖ ^ 2 ≤ ε := by
    have := pow_le_pow_left₀ (norm_nonneg _) h4.le 2
    rwa [Real.sq_sqrt hε.le] at this
  linarith

theorem gv_nonneg {W : Window} (hW : W ≤ U) (φ : Test U) : 0 ≤ gv (W : Set ℂ) φ := by
  obtain ⟨v, h1, -⟩ := gv_riesz hU hW φ
  rw [h1]; positivity

theorem gv_mono {W W' : Window} (h : W ≤ W') (hW : W' ≤ U) (φ : Test U) :
    gv (W : Set ℂ) φ ≤ gv (W' : Set ℂ) φ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, hf, h1⟩ := dual_ge hU (h.trans hW) φ hε
  have h2 := dual_le hU hW φ (zs_mono h hf)
  rw [energy_sub h hf] at h2
  linarith

end Adm

section
variable {U : Window} (hU : Bornology.IsBounded (points U))
include hU

theorem adm : ZBAdmissible U := zbAdmissible_of_isBounded hU

theorem dual_le {W : Window} (hW : W ≤ U) (φ : Test U) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (W : Set ℂ)) :
    2 * ∫ z, f z * φ z ≤ dirichletEnergyOn W f + gv (W : Set ℂ) φ := Adm.dual_le (adm hU) hW φ hf

theorem dual_ge {W : Window} (hW : W ≤ U) (φ : Test U) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ zeroSpace (W : Set ℂ), gv (W : Set ℂ) φ - ε ≤ 2 * (∫ z, f z * φ z) - dirichletEnergyOn W f :=
  Adm.dual_ge (adm hU) hW φ hε

theorem gv_nonneg {W : Window} (hW : W ≤ U) (φ : Test U) : 0 ≤ gv (W : Set ℂ) φ :=
  Adm.gv_nonneg (adm hU) hW φ

theorem gv_mono {W W' : Window} (h : W ≤ W') (hW : W' ≤ U) (φ : Test U) :
    gv (W : Set ℂ) φ ≤ gv (W' : Set ℂ) φ := Adm.gv_mono (adm hU) h hW φ

end
end CriticalFK.P201
