import CriticalFK.P788Field

/-! P788: the sphere observation, conditioned on the radial data. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P788
open S49 P605

variable {K : ℝ} {F : ℝ × Fld (coreWin K) → ℝ≥0∞}

/-- The sphere, conditioned on the radial data. -/
theorem sphere_eq (m : ℝ) (hF : Measurable F) (hFs : ∀ x, m < |x.1| → F x = 0) :
    ∫⁻ p, F (centredSphere K p) ∂heightLaw = 2 * ∫⁻ a, avg K F a ∂radHeight m := by
  let g : ℝ × S01.ShapeSample → ℝ≥0∞ := fun p => F (centredSphere K p)
  have hg : Measurable g := hF.comp (measurable_centredSphere K)
  let e : (Rad × PlaneField) → S01.ShapeSample := fun x => (x.1.1, x.1.2, x.2)
  have he : MeasurePreserving e (radLaw.prod S01.lateralLaw) S01.shapeLaw :=
    measurePreserving_prodAssoc S01.vectorWiener S01.vectorWiener S01.lateralLaw
  have hge : Measurable fun x : ℝ × (Rad × PlaneField) => g (x.1, e x.2) :=
    hg.comp (measurable_fst.prodMk (he.measurable.comp measurable_snd))
  -- one height
  have h1 (h : ℝ) : ∫⁻ ω, g (h, ω) ∂S01.shapeLaw = ∫⁻ w, avg K F (w, h) ∂radLaw := by
    have m1 : Measurable fun ω : S01.ShapeSample => g (h, ω) := hg.comp measurable_prodMk_left
    have m2 : Measurable fun x : Rad × PlaneField => g (h, e x) := m1.comp he.measurable
    have e1 : ∫⁻ ω, g (h, ω) ∂S01.shapeLaw = ∫⁻ x, g (h, e x) ∂radLaw.prod S01.lateralLaw :=
      (he.lintegral_comp m1).symm
    rw [e1, lintegral_prod (fun x : Rad × PlaneField => g (h, e x)) m2.aemeasurable]
    refine lintegral_congr_ae (ae_cont.mono fun w hw => ?_)
    show ∫⁻ Y, F (centredSphere K (h, (w.1, w.2, Y))) ∂S01.lateralLaw = avg K F (w, h)
    unfold avg latCore
    rw [lintegral_map (f := fun G => F (paint K w h G)) (hF.comp (measurable_paint K w h)) (meas_rest K)]
    simp only [paint_rest hw]
  -- outside the interval nothing is seen
  have h2 (h : ℝ) (hh : h ∉ Icc (-m) m) : ∫⁻ ω, g (h, ω) ∂S01.shapeLaw = 0 := by
    have : m < |h| := by
      by_contra hc
      exact hh (abs_le.1 (not_lt.1 hc))
    simp only [g, centredSphere, hFs (h, _) this, lintegral_zero]
  -- the average agrees a.e. with a measurable function
  let A : Rad × ℝ → ℝ≥0∞ := fun a => ∫⁻ Y, g (a.2, e (a.1, Y)) ∂S01.lateralLaw
  have hA : Measurable A := by
    have m1 : Measurable fun x : (Rad × ℝ) × PlaneField => (x.1.2, (x.1.1, x.2)) :=
      measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)
    have m2 := hge.comp m1
    exact Measurable.lintegral_prod_right' (f := fun x : (Rad × ℝ) × PlaneField => g (x.1.2, e (x.1.1, x.2))) m2
  have hAe : ∀ᵐ a ∂radHeight m, avg K F a = A a := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_cont] with a ha
    unfold avg latCore
    rw [lintegral_map (f := fun G => F (paint K a.1 a.2 G)) (hF.comp (measurable_paint K a.1 a.2)) (meas_rest K)]
    simp only [paint_rest ha]
    rfl
  have hav : AEMeasurable (avg K F) (radHeight m) := ⟨A, hA, hAe⟩
  have h3 : ∫⁻ h, ∫⁻ ω, g (h, ω) ∂S01.shapeLaw ∂volume =
      ∫⁻ h in Icc (-m) m, ∫⁻ ω, g (h, ω) ∂S01.shapeLaw :=
    (setLIntegral_eq_of_support_subset fun h hh => by
      by_contra hc
      exact hh (h2 h hc)).symm
  show ∫⁻ p, g p ∂heightLaw = _
  rw [heightLaw, lintegral_prod _ hg.aemeasurable, lintegral_smul_measure, smul_eq_mul, h3]
  congr 1
  simp only [h1]
  exact (lintegral_prod_symm _ hav).symm

end CriticalFK.P788
