import CriticalFK.P30Rect

/-! P335: the exact area identity for a family of parallel segments. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P335
open CriticalFK.S15 CriticalFK.P30

theorem lintegral_parallelogram_eq (p u v : ℂ) (h : crs u v ≠ 0) (F : ℂ → ℝ≥0∞)
    (hF : Measurable F) :
    ENNReal.ofReal |crs u v| * ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ t in Icc (0 : ℝ) 1,
      F (p + s • u + t • v) =
      ∫⁻ z in ((fun z : ℂ => p + (z.re • u + z.im • v)) ''
        (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1)), F z := by
  let L : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight u + Complex.imCLM.smulRight v
  have hL : ∀ z, L z = z.re • u + z.im • v := fun z => rfl
  have hdet : L.det = crs u v := by
    have : (L : ℂ →ₗ[ℝ] ℂ).det = crs u v := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, hL, crs]
      ring
    exact this
  have hinj : Function.Injective fun z => p + L z := fun a b e => by
    have h1 := add_left_cancel e
    rw [hL, hL] at h1
    have e1 := congrArg Complex.re h1
    have e2 := congrArg Complex.im h1
    simp at e1 e2
    have a1 : (a.re - b.re) * crs u v = 0 := by rw [crs]; linear_combination v.im * e1 - v.re * e2
    have a2 : (a.im - b.im) * crs u v = 0 := by rw [crs]; linear_combination u.re * e2 - u.im * e1
    exact Complex.ext (sub_eq_zero.1 ((mul_eq_zero.1 a1).resolve_right h))
      (sub_eq_zero.1 ((mul_eq_zero.1 a2).resolve_right h))
  have hS : MeasurableSet (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :=
    (Complex.measurable_re measurableSet_Icc).inter (Complex.measurable_im measurableSet_Icc)
  have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (f := fun z => p + L z) (f' := fun _ => L)
    (fun z _ => (L.hasFDerivAt.const_add p).hasFDerivWithinAt) hinj.injOn F
  rw [hdet] at h1
  have hG : Measurable fun z => F (p + L z) := hF.comp (by fun_prop)
  simp_rw [← hL]
  rw [h1, lintegral_const_mul _ hG]
  congr 1
  have h2 := Complex.volume_preserving_equiv_real_prod.symm
  have h3 : (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) =
      Complex.measurableEquivRealProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := rfl
  have h4 := (h2.setLIntegral_comp_preimage hS hG)
  rw [← h4]
  have h5 : Complex.measurableEquivRealProd.symm ⁻¹' (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) =
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨a, b⟩
    simp only [mem_preimage, Complex.mem_reProdIm, mem_prod]
    exact Iff.rfl
  rw [h5, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun a => F (p + L (Complex.measurableEquivRealProd.symm a)))
      (hG.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
  refine lintegral_congr fun s => lintegral_congr fun t => ?_
  rw [hL]
  simp [Complex.measurableEquivRealProd_symm_apply, add_assoc]

end CriticalFK.P335
