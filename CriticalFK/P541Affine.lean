import CriticalFK.S16DefsConformal
import CriticalFK.P30Ten2
import IGBlueprint.Lib.N21_2FinTests
import IGBlueprint.Lib.N26_1Capacity
import MoT.SRO5A
import Mathlib.Analysis.Complex.Conformal

/-! P541: the analytic end of p. 149--150 on the plane. A homeomorphic limit whose weak derivatives are its
classical ones and which has the same reading in the four directions almost everywhere is affine. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P541

/-- The classical partial derivatives are the weak ones. -/
def WeakPartials (G : ℂ → ℂ) : Prop :=
  ∀ (φ : PlaneTest) (i : Fin 2),
    (∫ z, fderiv ℝ (fun w => φ w) z ((![1, Complex.I] : Fin 2 → ℂ) i) • G z) =
      -(∫ z, φ z • fderiv ℝ G z ((![1, Complex.I] : Fin 2 → ℂ) i))

/-- An injective entire function is affine. -/
theorem affine_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hi : Function.Injective f) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, f z = a * z + b := by
  -- off the unit disc f stays away from f 0
  have hop : IsOpen (f '' Metric.ball 0 1) := by
    refine P30.isOpen_image_holo Metric.isOpen_ball hf.differentiableOn hi.injOn
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop (f 0) ⟨0, Metric.mem_ball_self one_pos, rfl⟩
  have hfar : ∀ z : ℂ, 1 ≤ ‖z‖ → ε ≤ ‖f z - f 0‖ := by
    intro z hz
    by_contra h
    push Not at h
    obtain ⟨w, hw, e⟩ := hb (mem_ball_iff_norm.2 h)
    have := hi e
    rw [mem_ball_zero_iff, this] at hw
    linarith
  let g : ℂ → ℂ := fun w => (f w⁻¹ - f 0)⁻¹
  have hne : ∀ w : ℂ, w ≠ 0 → f w⁻¹ - f 0 ≠ 0 := fun w hw =>
    sub_ne_zero.2 (hi.ne (inv_ne_zero hw))
  have hgd : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ g w := fun w hw =>
    (((hf _).comp w (differentiableAt_inv hw)).sub_const _).inv (hne w hw)
  have hgb : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 → ‖g w‖ ≤ ε⁻¹ := fun w hw h1 => by
    rw [norm_inv]
    exact inv_anti₀ hε (hfar _ (by rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.2 hw)).2 h1))
  have hlim := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    (f := g) (c := 0) (by filter_upwards [self_mem_nhdsWithin] with w hw using hgd w hw)
    ⟨ε⁻¹ + ‖g 0‖, by
      rw [eventually_map]
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)]
        with w hw h1
      exact (norm_sub_le _ _).trans (by linarith [hgb w hw (by simpa using h1)])⟩
  set l := limUnder (𝓝[≠] (0 : ℂ)) g with hl
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝[≠] 0) := tendsto_inv₀_cobounded'
  have h2 : Tendsto (fun z => (f z - f 0)⁻¹) (Bornology.cobounded ℂ) (𝓝 l) := by
    refine (hlim.comp hinv).congr fun z => ?_
    simp [g]
  have hl0 : l = 0 := by
    by_contra hne0
    have h3 : Tendsto (fun z => f z - f 0) (Bornology.cobounded ℂ) (𝓝 l⁻¹) := by
      simpa using h2.inv₀ hne0
    -- then f is bounded, hence constant
    have h4 : ∀ᶠ z in Bornology.cobounded ℂ, ‖f z - f 0‖ < ‖l⁻¹‖ + 1 :=
      h3.norm.eventually_lt_const (by linarith)
    obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h4
    have hbd : Bornology.IsBounded (range f) := by
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
        hf.continuous.continuousOn
      refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨max C (‖l⁻¹‖ + 1 + ‖f 0‖), ?_⟩
      rintro _ ⟨z, rfl⟩
      rw [mem_closedBall_zero_iff]
      by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
      · exact (hC z hz).trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        have h5 := hR hz
        have := norm_sub_norm_le (f z) (f 0)
        linarith
    exact zero_ne_one (hi (hf.apply_eq_apply_of_bounded hbd 0 1))
  have h5 : Tendsto (fun z => f z - f 0) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    have h6 : Tendsto (fun z => (f z - f 0)⁻¹) (Bornology.cobounded ℂ) (𝓝[≠] 0) := by
      rw [hl0] at h2
      refine tendsto_nhdsWithin_iff.2 ⟨h2, ?_⟩
      filter_upwards [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem (i := 0) trivial] with z hz
      refine inv_ne_zero (sub_ne_zero.2 (hi.ne fun e => hz ?_))
      rw [e]; simp
    simpa [Function.comp_def] using tendsto_inv₀_nhdsNE_zero.comp h6
  obtain ⟨a, ha, he⟩ := MoT.SRO5.plane_auto (f := fun z => f z - f 0) (hf.sub_const _)
    (fun x y h => hi (sub_left_injective h)) (sub_self _) h5
  refine ⟨a, f 0, ha, fun z => ?_⟩
  have h7 : f z - f 0 = a * z := congrFun he z
  linear_combination h7

/-- Partial derivative of a test, as a test. -/
def partialTest (φ : PlaneTest) (v : ℂ) : PlaneTest :=
  ⟨fun z => fderiv ℝ (fun w => φ w) z v,
    (φ.contDiff.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const,
    φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v, subset_univ _⟩

theorem partialTest_apply (φ : PlaneTest) (v z : ℂ) :
    partialTest φ v z = fderiv ℝ (fun w => φ w) z v := rfl

/-- Second derivatives of a test commute. -/
theorem partialTest_comm (φ : PlaneTest) (v w z : ℂ) :
    fderiv ℝ (fun u => partialTest φ v u) z w = fderiv ℝ (fun u => partialTest φ w u) z v := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => φ u) := φ.contDiff
  have hd : ∀ v, fderiv ℝ (fun u => partialTest φ v u) z =
      (fderiv ℝ (fderiv ℝ (fun u => φ u)) z).flip v := by
    intro v
    have h1 : DifferentiableAt ℝ (fderiv ℝ (fun u => φ u)) z :=
      (h.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).differentiable (by simp) z
    ext u
    change fderiv ℝ (fun u => fderiv ℝ (fun w => φ w) u v) z u = _
    rw [fderiv_clm_apply h1 (differentiableAt_const v)]
    simp
  rw [hd, hd]
  have hs : IsSymmSndFDerivAt ℝ (fun u => φ u) z :=
    h.contDiffAt.isSymmSndFDerivAt (by simp)
  exact hs w v

/-- **The analytic step.** -/
theorem holomorphic_of {G : ℂ → ℂ} (hc : Continuous G) (hw : WeakPartials G)
    (hcr : ∀ᵐ z, fderiv ℝ G z Complex.I = Complex.I * fderiv ℝ G z 1) : Differentiable ℂ G := by
  have h1 : ∀ φ : PlaneTest, (∫ z, partialTest φ 1 z • G z) = -(∫ z, φ z • fderiv ℝ G z 1) :=
    fun φ => hw φ 0
  have h2 : ∀ φ : PlaneTest, (∫ z, partialTest φ Complex.I z • G z) =
      -(Complex.I * ∫ z, φ z • fderiv ℝ G z 1) := fun φ => by
    refine (hw φ 1).trans ?_
    rw [← integral_const_mul]
    congr 1
    refine integral_congr_ae (hcr.mono fun z hz => ?_)
    change φ z • fderiv ℝ G z Complex.I = Complex.I * φ z • fderiv ℝ G z 1
    rw [hz]
    simp only [Complex.real_smul]
    ring
  -- the Laplacian of every test integrates to zero against G
  have hlap : ∀ φ : PlaneTest, (∫ z, partialTest (partialTest φ 1) 1 z • G z) +
      ∫ z, partialTest (partialTest φ Complex.I) Complex.I z • G z = 0 := fun φ => by
    have e : (∫ z, partialTest (partialTest φ 1) Complex.I z • G z) =
        ∫ z, partialTest (partialTest φ Complex.I) 1 z • G z := by
      congr 1; funext z
      rw [partialTest_apply, partialTest_apply, partialTest_comm]
    rw [h2, h1] at e
    rw [h1, h2]
    linear_combination -Complex.I * e - (∫ z, partialTest φ 1 z • fderiv ℝ G z 1) * Complex.I_mul_I
  have hint : ∀ φ : PlaneTest, Integrable fun z => φ z • G z := fun φ =>
    ((φ.contDiff.continuous).smul hc).integrable_of_hasCompactSupport φ.hasCompactSupport.smul_right
  have hharm : ∀ L : ℂ →L[ℝ] ℝ, Harmonic univ fun z => L (G z) := by
    intro L
    refine Lib.N21_2Fin.harmonic_of_weak isOpen_univ (L.continuous.comp hc).continuousOn fun ψ => ?_
    let φ : PlaneTest := ⟨ψ.1, ψ.2.1, ψ.2.2.1, subset_univ _⟩
    have e := Lib.N26_1.cmTestOn_eq_negLap (U := ⟨univ, isOpen_univ⟩) ψ
    have e2 : ∀ z, LQGMetric.MarkovHarm.cmTestOn (U := ⟨univ, isOpen_univ⟩) ψ z =
        -(partialTest (partialTest φ 1) 1 z + partialTest (partialTest φ Complex.I) Complex.I z) / (2 * Real.pi) :=
      fun z => congrFun e z
    simp_rw [e2]
    have h3 : ∀ z, L (G z) * (-(partialTest (partialTest φ 1) 1 z +
        partialTest (partialTest φ Complex.I) Complex.I z) / (2 * Real.pi)) =
        -(2 * Real.pi)⁻¹ * L (partialTest (partialTest φ 1) 1 z • G z +
          partialTest (partialTest φ Complex.I) Complex.I z • G z) := fun z => by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    simp_rw [h3]
    have h4 := L.integral_comp_comm ((hint (partialTest (partialTest φ 1) 1)).add
      (hint (partialTest (partialTest φ Complex.I) Complex.I)))
    simp only [Pi.add_apply] at h4
    rw [integral_const_mul, h4, integral_add (hint _) (hint _), hlap, map_zero, mul_zero]
  have hsm : ∀ L : ℂ →L[ℝ] ℝ, ContDiff ℝ 2 fun z => L (G z) := fun L =>
    contDiff_iff_contDiffAt.2 fun z => (hharm L z (mem_univ z)).1
  have hG : ContDiff ℝ 2 G := by
    have e : G = fun z => (Complex.reCLM (G z) : ℂ) + (Complex.imCLM (G z) : ℂ) * Complex.I := by
      funext z; exact (Complex.re_add_im _).symm
    rw [e]
    exact (Complex.ofRealCLM.contDiff.comp (hsm Complex.reCLM)).add
      ((Complex.ofRealCLM.contDiff.comp (hsm Complex.imCLM)).mul contDiff_const)
  have hcd : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  have hall : ∀ z, fderiv ℝ G z Complex.I = Complex.I * fderiv ℝ G z 1 := by
    have := Continuous.ae_eq_iff_eq (μ := (volume : Measure ℂ))
      (f := fun z => fderiv ℝ G z Complex.I) (g := fun z => Complex.I * fderiv ℝ G z 1)
      (hcd.clm_apply continuous_const) (continuous_const.mul (hcd.clm_apply continuous_const))
    exact fun z => congrFun (this.1 hcr) z
  intro z
  exact differentiableAt_complex_iff_differentiableAt_real.2
    ⟨hG.differentiable (by norm_num) z, by simpa using hall z⟩

/-- Equal readings in the four directions, and a positive determinant, make the differential complex linear. -/
theorem conformal_of_readings {A : ℂ →L[ℝ] ℂ} (hd : 0 < (S16.differentialMatrix A).det)
    (h01 : ‖A 1‖ = ‖A Complex.I‖) (h23 : ‖A (S16.axis 2)‖ = ‖A (S16.axis 3)‖) :
    A Complex.I = Complex.I * A 1 := by
  set a := A 1 with ha
  set b := A Complex.I with hb
  have s0 : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 zero_lt_two).ne'
  have a2 : A (S16.axis 2) = (Real.sqrt 2)⁻¹ • (a + b) := by
    rw [ha, hb, ← map_add, ← map_smul]; congr 1
    show (1 + Complex.I) / (Real.sqrt 2 : ℂ) = _
    rw [Complex.real_smul]; push_cast; rw [div_eq_inv_mul]
  have a3 : A (S16.axis 3) = (Real.sqrt 2)⁻¹ • (b - a) := by
    rw [ha, hb, ← map_sub, ← map_smul]; congr 1
    show (-1 + Complex.I) / (Real.sqrt 2 : ℂ) = _
    rw [Complex.real_smul]; push_cast; rw [div_eq_inv_mul]; ring
  rw [a2, a3, norm_smul, norm_smul] at h23
  have h23' := mul_left_cancel₀ (norm_ne_zero_iff.2 s0) h23
  have n : ∀ z : ℂ, ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have e1 : a.re * a.re + a.im * a.im = b.re * b.re + b.im * b.im := by rw [← n, ← n, h01]
  have e2 : a.re * b.re + a.im * b.im = 0 := by
    have := congrArg (· ^ 2) h23'
    simp only [n, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at this
    linarith
  have hdet : (S16.differentialMatrix A).det = a.re * b.im - b.re * a.im := by
    simp [S16.differentialMatrix, Matrix.det_fin_two, ha, hb]
  rw [hdet] at hd
  -- b = ± i a, the determinant decides
  have e3 : (b.re + a.im) ^ 2 + (b.im - a.re) ^ 2 = 2 * ((a.re * a.re + a.im * a.im) - (a.re * b.im - b.re * a.im)) := by
    linear_combination -e1
  have e4 : (a.re * b.im - b.re * a.im) ^ 2 = (a.re * a.re + a.im * a.im) ^ 2 := by
    linear_combination -(a.re * b.re + a.im * b.im) * e2 - (a.re * a.re + a.im * a.im) * e1
  have e5 : a.re * b.im - b.re * a.im = a.re * a.re + a.im * a.im :=
    (sq_eq_sq₀ hd.le (by nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im])).1 e4
  rw [e5, sub_self, mul_zero] at e3
  have e6 : b.re + a.im = 0 := by nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
  have e7 : b.im - a.re = 0 := by nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
  apply Complex.ext
  · simp; linarith
  · simp; linarith

theorem affine_of {G : ℂ → ℂ} (hc : Continuous G) (hi : Function.Injective G) (hw : WeakPartials G)
    (hcr : ∀ᵐ z, 0 < (S16.differentialMatrix (fderiv ℝ G z)).det ∧
      ‖fderiv ℝ G z 1‖ = ‖fderiv ℝ G z Complex.I‖ ∧
      ‖fderiv ℝ G z (S16.axis 2)‖ = ‖fderiv ℝ G z (S16.axis 3)‖) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, G z = a * z + b :=
  affine_of_entire (holomorphic_of hc hw (hcr.mono fun _ h => conformal_of_readings h.1 h.2.1 h.2.2)) hi

end CriticalFK.P541
