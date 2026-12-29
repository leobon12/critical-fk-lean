import CriticalFK.F03BoundaryIntegrability

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma complexSqrt_tendsto_upper {ι : Type*} {l : Filter ι} {f : ι → ℂ} {z : ℂ}
    (hf : Tendsto f l (𝓝 z)) (hz : 0 ≤ z.im) (him : ∀ᶠ i in l, 0 ≤ (f i).im) :
    Tendsto (fun i => Complex.sqrt (f i)) l (𝓝 (Complex.sqrt z)) := by
  let g := fun w : ℂ => (sqrt ((‖w‖ + w.re) / 2) : ℂ) +
    (sqrt ((‖w‖ - w.re) / 2) : ℂ) * Complex.I
  have hg : Continuous g := by dsimp [g]; fun_prop
  have he (w : ℂ) (hw : 0 ≤ w.im) : Complex.sqrt w = g w := by
    rw [Complex.sqrt_eq_real_add_ite, if_pos hw, one_mul]
  rw [he z hz]
  apply (hg.continuousAt.tendsto.comp hf).congr'
  filter_upwards [him] with i hi
  exact (he (f i) hi).symm

lemma ellipticRadicand_vertical_re (A y θ : ℝ) :
    (ellipticRadicand ((A : ℂ) + (y : ℂ) * Complex.I) θ).re = cutParam A 1 θ := by
  simp only [ellipticRadicand, cutParam, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
    sub_zero, zero_add, add_zero, mul_one, one_mul]

lemma ellipticRadicand_vertical_im (A y θ : ℝ) :
    (ellipticRadicand ((A : ℂ) + (y : ℂ) * Complex.I) θ).im = y * cos θ ^ 2 := by
  simp only [ellipticRadicand, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
    sub_zero, zero_add, add_zero, mul_one]

/-- The principal elliptic integral has its upper boundary value on the negative real axis. -/
lemma complexJminus_tendsto_negative_upper {A : ℝ} (hA : A < 0) :
    Tendsto (fun y : ℝ => complexJminus ((A : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (complexJminus (A : ℂ))) := by
  obtain ⟨α, hα, hz, C, hC, hbound⟩ := negative_cut_simple_zero hA
  let F := fun y θ : ℝ => 1 / Complex.sqrt (ellipticRadicand ((A : ℂ) + (y : ℂ) * Complex.I) θ)
  have hm (y : ℝ) : AEStronglyMeasurable (F y) (volume.restrict (uIoc 0 (π / 2))) := by
    exact (measurable_const.div (complexSqrt_measurable.comp
      (ellipticRadicand_continuous _).measurable)).aestronglyMeasurable
  have hn (θ : ℝ) (hθ : θ ∈ Icc 0 (π / 2)) (hne : θ ≠ α) : 0 < |cutParam A 1 θ| := by
    have hd : 0 < |θ - α| := abs_pos.mpr (sub_ne_zero.mpr hne)
    exact (mul_pos hC hd).trans_le (hbound θ hθ)
  have hdom : ∀ y : ℝ, ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (π / 2) →
      ‖F y θ‖ ≤ 1 / sqrt |cutParam A 1 θ| := by
    intro y
    filter_upwards [Measure.ae_ne volume α] with θ hne hθ
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hθ
    have hlow := Complex.abs_re_le_norm (ellipticRadicand ((A : ℂ) + (y : ℂ) * Complex.I) θ)
    rw [ellipticRadicand_vertical_re] at hlow
    dsimp [F]
    rw [norm_div, norm_one, norm_complexSqrt]
    exact one_div_le_one_div_of_le (sqrt_pos.mpr (hn θ ⟨hθ.1.le, hθ.2⟩ hne))
      (sqrt_le_sqrt hlow)
  have hlim : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (π / 2) →
      Tendsto (fun y => F y θ) (𝓝[>] 0) (𝓝 (F 0 θ)) := by
    filter_upwards [Measure.ae_ne volume α] with θ hne hθ
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hθ
    have he0 : ellipticRadicand ((A : ℂ) + (0 : ℂ) * Complex.I) θ ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      have hre := ellipticRadicand_vertical_re A 0 θ
      simp only [Complex.ofReal_zero] at hre
      rw [hre, Complex.zero_re] at hr
      exact (hn θ ⟨hθ.1.le, hθ.2⟩ hne).ne' (by rw [hr, abs_zero])
    have ht : Tendsto (fun y : ℝ => ellipticRadicand ((A : ℂ) + (y : ℂ) * Complex.I) θ)
        (𝓝[>] 0) (𝓝 (ellipticRadicand ((A : ℂ) + (0 : ℂ) * Complex.I) θ)) := by
      have hcont : Continuous (fun y : ℝ => ellipticRadicand ((A : ℂ) + (y : ℂ) * Complex.I) θ) := by
        unfold ellipticRadicand
        fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hs := complexSqrt_tendsto_upper ht
      (by
        have him := ellipticRadicand_vertical_im A 0 θ
        simp only [Complex.ofReal_zero, zero_mul] at him
        simpa only [zero_mul, add_zero] using him.ge)
      (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [ellipticRadicand_vertical_im]
        exact mul_nonneg hy.le (sq_nonneg _))
    exact tendsto_const_nhds.div hs (complexSqrt_ne_zero he0)
  have hi := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := π / 2) (F := F) (f := F 0)
    (fun θ => 1 / sqrt |cutParam A 1 θ|)
    (Eventually.of_forall hm) (Eventually.of_forall hdom)
    (negative_cut_inverse_root_integrable hA) hlim
  have h := hi.const_mul (2 / (π : ℂ))
  simpa only [F, complexJminus, ellipticRadicand, Complex.ofReal_zero, zero_mul, add_zero] using h

end CriticalFK.F03
