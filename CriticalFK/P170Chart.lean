import CriticalFK.P170Direction
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Inverse
import IGBlueprint.Lib.N79_1RingUnique

/-! P170: cut-off weight and exponential test functions of a conformal map. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology InteractingSLE InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate Laplacian Manifold
namespace CriticalFK.P170

variable {φ : ℂ → ℂ} {D V : Set ℂ}

/-- A smooth cut-off between a bounded set and an open set. -/
theorem exists_cutoff (hD : IsOpen D) (hV : Bornology.IsBounded V) (hVD : closure V ⊆ D) :
    ∃ (χ : ℂ → ℝ) (L : Set ℂ), ContDiff ℝ 3 χ ∧ IsCompact L ∧ L ⊆ D ∧ (∀ z ∉ L, χ z = 0) ∧
      (∀ z ∈ closure V, ∀ᶠ w in 𝓝 z, χ w = 1) ∧ ∀ z, χ z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨L, hL, hKL, hLD⟩ := exists_compact_between hV.isCompact_closure hD hVD
  obtain ⟨χ, h1, h0, h01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ) (n := 3)
    isClosed_closure hKL
  exact ⟨χ, L, contMDiff_iff_contDiff.1 χ.contMDiff, hL, hLD, h0,
    fun z hz => h1.filter_mono (nhds_le_nhdsSet hz), h01⟩

theorem continuous_cut {χ : ℂ → ℝ} {L : Set ℂ} (hD : IsOpen D) (hχ : Continuous χ) (hL : IsCompact L)
    (hLD : L ⊆ D) (h0 : ∀ z ∉ L, χ z = 0) {f : ℂ → ℝ} (hf : ContinuousOn f D) :
    Continuous fun z => χ z * f z := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ D
  · exact hχ.continuousAt.mul (hf.continuousAt (hD.mem_nhds hz))
  · have : ∀ᶠ w in 𝓝 z, χ w * f w = 0 := by
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hz (hLD h)] with w hw
      rw [h0 w hw, zero_mul]
    exact (continuousAt_const (y := (0 : ℝ))).congr (this.mono fun w h => h.symm)

theorem contDiff_cut {χ : ℂ → ℝ} {L : Set ℂ} (hD : IsOpen D) (hχ : ContDiff ℝ 3 χ) (hL : IsCompact L)
    (hLD : L ⊆ D) (h0 : ∀ z ∉ L, χ z = 0) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 3 f D) :
    ContDiff ℝ 3 fun z => χ z * f z := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ D
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hD.mem_nhds hz))
  · have : (fun w => χ w * f w) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hz (hLD h)] with w hw
      rw [h0 w hw, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- The squared derivative, continued to a continuous weight between two positive constants. -/
theorem exists_weight (hD : IsOpen D) (hφ : DifferentiableOn ℂ φ D) (hi : InjOn φ D)
    (hV : Bornology.IsBounded V) (hVD : closure V ⊆ D) :
    ∃ (ρ : ℂ → ℝ) (c C : ℝ), Continuous ρ ∧ 0 < c ∧ (∀ z, c ≤ ρ z ∧ ρ z ≤ C) ∧
      ∀ z ∈ closure V, ρ z = ‖deriv φ z‖ ^ 2 := by
  obtain ⟨χ, L, hχ, hL, hLD, h0, h1, h01⟩ := exists_cutoff hD hV hVD
  have hd : ContinuousOn (fun z => ‖deriv φ z‖ ^ 2) D :=
    ((hφ.deriv hD).continuousOn.norm).pow 2
  have hpos : ∀ z ∈ D, 0 < ‖deriv φ z‖ ^ 2 := fun z hz =>
    pow_pos (norm_pos_iff.2 (IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn hD hφ hi hz)) 2
  let ρ : ℂ → ℝ := fun z => χ z * ‖deriv φ z‖ ^ 2 + (1 - χ z)
  have hρ : Continuous ρ := (continuous_cut hD hχ.continuous hL hLD h0 hd).add
    (continuous_const.sub hχ.continuous)
  have hρ0 (z : ℂ) : 0 < ρ z := by
    by_cases hz : z ∈ L
    · rcases (h01 z).2.lt_or_eq with h | h
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (h01 z).1 (sq_nonneg _)) (by linarith)
      · simp only [ρ, h, one_mul, sub_self, add_zero]; exact hpos z (hLD hz)
    · simp [ρ, h0 z hz]
  have hout (z : ℂ) (hz : z ∉ L) : ρ z = 1 := by simp [ρ, h0 z hz]
  obtain ⟨c, hc, hcL⟩ : ∃ c > 0, ∀ z ∈ L, c ≤ ρ z := by
    rcases L.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun z hz => hz.elim⟩
    · obtain ⟨z, hz, hm⟩ := hL.exists_isMinOn hne hρ.continuousOn
      exact ⟨ρ z, hρ0 z, fun w hw => hm hw⟩
  obtain ⟨C, hC⟩ := (hL.image hρ).bddAbove
  refine ⟨ρ, min c 1, max C 1, hρ, lt_min hc one_pos, fun z => ?_, fun z hz => ?_⟩
  · by_cases hz : z ∈ L
    · exact ⟨(min_le_left _ _).trans (hcL z hz), (hC ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩
    · rw [hout z hz]; exact ⟨min_le_right _ _, le_max_right _ _⟩
  · have := (h1 z hz).self_of_nhds
    simp [ρ, this]

/-- The exponential of a linear form of a conformal map. -/
def expForm (φ : ℂ → ℂ) (e : ℂ) (ν : ℝ) (z : ℂ) : ℝ := Real.exp (ν * along e (φ z))

theorem expForm_fderiv (hD : IsOpen D) (hφ : DifferentiableOn ℂ φ D) (e : ℂ) (ν : ℝ) {z : ℂ}
    (hz : z ∈ D) (v : ℂ) :
    HasFDerivAt (expForm φ e ν)
      ((expForm φ e ν z * ν) • (Complex.reCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (conj e * deriv φ z)).restrictScalars ℝ))) z := by
  have h1 : HasFDerivAt φ ((ContinuousLinearMap.toSpanSingleton ℂ (deriv φ z)).restrictScalars ℝ) z :=
    ((hφ.differentiableAt (hD.mem_nhds hz)).hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have h2 : HasFDerivAt (fun w => conj e * φ w)
      ((ContinuousLinearMap.toSpanSingleton ℂ (conj e * deriv φ z)).restrictScalars ℝ) z := by
    refine (h1.const_mul (conj e)).congr_fderiv ?_
    ext w <;> simp <;> ring
  have h3 := (Complex.reCLM.hasFDerivAt.comp z h2).const_mul ν
  refine h3.exp.congr_fderiv ?_
  rw [smul_smul]
  rfl

theorem expForm_contDiffOn (hD : IsOpen D) (hφ : DifferentiableOn ℂ φ D) (e : ℂ) (ν : ℝ) :
    ContDiffOn ℝ 3 (expForm φ e ν) D := by
  have h1 : ContDiffOn ℝ 3 φ D := (hφ.contDiffOn hD).restrict_scalars ℝ
  exact ((contDiffOn_const (c := ν)).mul (Complex.reCLM.contDiff.comp_contDiffOn
    ((contDiffOn_const (c := conj e)).mul h1))).exp

/-- The generator of planar Brownian motion on the exponential. -/
theorem expForm_gen (hD : IsOpen D) (hφ : DifferentiableOn ℂ φ D) {e : ℂ} (he : ‖e‖ = 1) (ν : ℝ) {z : ℂ}
    (hz : z ∈ D) : planarGen (expForm φ e ν) z =
      ν ^ 2 / 2 * ‖deriv φ z‖ ^ 2 * expForm φ e ν z := by
  have hf (w : ℂ) (hw : w ∈ D) (v : ℂ) : fderiv ℝ (expForm φ e ν) w v =
      expForm φ e ν w * ν * (conj e * deriv φ w * v).re := by
    rw [(expForm_fderiv hD hφ e ν hw v).fderiv]
    simp [mul_comm]
  have hsm : ContDiffAt ℝ 2 (fderiv ℝ (expForm φ e ν)) z :=
    ((expForm_contDiffOn hD hφ e ν).contDiffAt (hD.mem_nhds hz)).fderiv_right (by norm_num)
  have h2 (v : ℂ) : iteratedFDeriv ℝ 2 (expForm φ e ν) z ![v, v] =
      expForm φ e ν z * ν ^ 2 * (conj e * deriv φ z * v).re ^ 2 +
        expForm φ e ν z * ν * (conj e * deriv (deriv φ) z * v * v).re := by
    rw [QuantumZipper.Dynkin.iteratedFDeriv_two_vec]
    have a1 : HasFDerivAt (fun w => fderiv ℝ (expForm φ e ν) w v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (expForm φ e ν)) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z
        (hsm.differentiableAt (by norm_num)).hasFDerivAt
    have a2 : HasFDerivAt (fun w => (conj e * deriv φ w * v).re)
        (Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ
          (conj e * deriv (deriv φ) z * v)).restrictScalars ℝ)) z := by
      have b1 : HasFDerivAt (deriv φ)
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv φ) z)).restrictScalars ℝ) z :=
        (((hφ.deriv hD).differentiableAt (hD.mem_nhds hz)).hasDerivAt.hasFDerivAt).restrictScalars ℝ
      have b2 : HasFDerivAt (fun w => conj e * deriv φ w * v)
          ((ContinuousLinearMap.toSpanSingleton ℂ
            (conj e * deriv (deriv φ) z * v)).restrictScalars ℝ) z := by
        refine ((b1.const_mul (conj e)).mul_const v).congr_fderiv ?_
        ext w <;> simp <;> ring
      exact Complex.reCLM.hasFDerivAt.comp z b2
    have a3 := ((expForm_fderiv hD hφ e ν hz v).mul_const ν).mul a2
    have a4 : (fun w => fderiv ℝ (expForm φ e ν) w v) =ᶠ[𝓝 z]
        fun w => expForm φ e ν w * ν * (conj e * deriv φ w * v).re := by
      filter_upwards [hD.mem_nhds hz] with w hw using hf w hw v
    have a5 := (a3.congr_of_eventuallyEq a4).unique a1
    have a6 := congrArg (fun l : ℂ →L[ℝ] ℝ => l v) a5
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at a6
    rw [← a6]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, Complex.reCLM_apply, smul_eq_mul]
    have c1 : v * (conj e * deriv φ z) = conj e * deriv φ z * v := by ring
    have c2 : v * (conj e * deriv (deriv φ) z * v) = conj e * deriv (deriv φ) z * v * v := by ring
    rw [c1, c2]; ring
  rw [planarGen, laplacian_eq_iteratedFDeriv_complexPlane]
  beta_reduce
  rw [h2, h2]
  have h3 : (conj e * deriv φ z * 1).re ^ 2 + (conj e * deriv φ z * Complex.I).re ^ 2 = ‖deriv φ z‖ ^ 2 := by
    have : ‖deriv φ z‖ ^ 2 = ‖conj e * deriv φ z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_conj, he, one_mul]
    rw [this, Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have h4 : (conj e * deriv (deriv φ) z * Complex.I * Complex.I).re =
      -(conj e * deriv (deriv φ) z * 1 * 1).re := by
    rw [mul_assoc, Complex.I_mul_I]; simp
  rw [h4, ← h3]; ring

/-- Test functions which agree with the exponential near the closure of `V`. -/
theorem exists_test (hD : IsOpen D) (hφ : DifferentiableOn ℂ φ D) (hV : Bornology.IsBounded V)
    (hVD : closure V ⊆ D) {e : ℂ} (he : ‖e‖ = 1) (ν : ℝ) :
    ∃ F : ℂ → ℝ, ContDiff ℝ 3 F ∧ HasCompactSupport F ∧ (∀ z ∈ closure V, F z = expForm φ e ν z) ∧
      ∀ z ∈ closure V, planarGen F z = ν ^ 2 / 2 * ‖deriv φ z‖ ^ 2 * F z := by
  obtain ⟨χ, L, hχ, hL, hLD, h0, h1, h01⟩ := exists_cutoff hD hV hVD
  have hev : ∀ z ∈ closure V, (fun w => χ w * expForm φ e ν w) =ᶠ[𝓝 z] expForm φ e ν := fun z hz =>
    (h1 z hz).mono fun w hw => by simp [hw]
  refine ⟨fun z => χ z * expForm φ e ν z, contDiff_cut hD hχ hL hLD h0 (expForm_contDiffOn hD hφ e ν),
    HasCompactSupport.intro hL fun z hz => by simp [h0 z hz], fun z hz => (hev z hz).self_of_nhds,
    fun z hz => ?_⟩
  have e1 : planarGen (fun w => χ w * expForm φ e ν w) z = planarGen (expForm φ e ν) z := by
    rw [planarGen, planarGen, (laplacian_congr_nhds (hev z hz)).self_of_nhds]
  rw [e1, expForm_gen hD hφ he ν (hVD hz)]
  exact congrArg _ (hev z hz).self_of_nhds.symm

end CriticalFK.P170
