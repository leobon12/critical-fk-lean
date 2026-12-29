import CriticalFK.P1180Glue
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! P1305: drawing the noise again when the marked points have an intensity which reads the kept part
only; and the character of the new noise on an event which does not notice the new draw. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open LQGMetric LQGMetric.Blueprint
open scoped ENNReal

namespace CriticalFK.P1305
open S10 P206 P1180

variable {D : Window} (P : AuxiliaryProjection D) {T : Type} [MeasurableSpace T]

/-- The noise is drawn again; the marked point stays. -/
def move (q : (AuxiliaryField × T) × PlaneField) : AuxiliaryField × T :=
  (glue (resid P q.1.1, q.2), q.1.2)

theorem measurable_moveMark : Measurable (move (T := T) P) :=
  (measurable_glue.comp (((measurable_resid P).comp measurable_fst.fst).prodMk measurable_snd)).prodMk
    measurable_fst.snd

/-- **The marked law does not notice the new draw.** -/
theorem map_move {κ θ : Kernel AuxiliaryField T} [IsSFiniteKernel κ] [IsSFiniteKernel θ]
    (h : ∀ᵐ J ∂auxiliaryLaw, κ J = θ (resid P J)) :
    ((auxiliaryLaw.compProd κ).prod (noiseLaw P)).map (move P) = auxiliaryLaw.compProd κ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m1 : Measurable fun q : (AuxiliaryField × T) × PlaneField => f (move P q) :=
    hf.comp (measurable_moveMark P)
  have m2 : Measurable fun q : (AuxiliaryField × PlaneField) × T => f (glue q.1, q.2) :=
    hf.comp ((measurable_glue.comp measurable_fst).prodMk measurable_snd)
  let H : AuxiliaryField × PlaneField → ℝ≥0∞ := fun q => ∫⁻ t, f (glue q, t) ∂θ q.1
  have hH : Measurable H :=
    Measurable.lintegral_kernel_prod_right' (κ := θ.comap Prod.fst measurable_fst) m2
  rw [lintegral_map hf (measurable_moveMark P), lintegral_prod _ m1.aemeasurable,
    Measure.lintegral_compProd m1.lintegral_prod_right', Measure.lintegral_compProd hf]
  have e1 : ∫⁻ J, ∫⁻ t, ∫⁻ z, f (move P ((J, t), z)) ∂noiseLaw P ∂κ J ∂auxiliaryLaw =
      ∫⁻ J, ∫⁻ z, H (resid P J, z) ∂noiseLaw P ∂auxiliaryLaw := by
    refine lintegral_congr_ae ?_
    filter_upwards [h] with J hJ
    have m3 : Measurable fun q : T × PlaneField => f (glue (resid P J, q.2), q.1) :=
      hf.comp ((measurable_glue.comp (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)
    have hs : SFinite (κ J) := inferInstance
    rw [hJ]
    exact lintegral_lintegral_swap m3.aemeasurable
  have e2 : ∫⁻ J, ∫⁻ z, H (resid P J, z) ∂noiseLaw P ∂auxiliaryLaw =
      ∫⁻ J, H (resid P J, P.map J.rep) ∂auxiliaryLaw := by
    rw [← lintegral_map (f := fun y => ∫⁻ z, H (y, z) ∂noiseLaw P) hH.lintegral_prod_right'
      (measurable_resid P), ← lintegral_prod _ hH.aemeasurable, ← indep_law P,
      lintegral_map hH ((measurable_resid P).prodMk (measurable_noise P))]
  rw [e1, e2]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with J hJ
  show ∫⁻ t, f (glue (resid P J, P.map J.rep), t) ∂θ (resid P J) = _
  rw [glue_noise, hJ]

theorem cis_zero_char (a v : ℝ) : cis a * charGaussian 0 v = charGaussian a v := by
  unfold cis charGaussian
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

/-- **The new noise on an event which does not notice it.** -/
theorem character_of_move {Γ : Measure (AuxiliaryField × T)} [SFinite Γ]
    (hm : (Γ.prod (noiseLaw P)).map (move P) = Γ) {C : Set (AuxiliaryField × T)}
    (hC : NullMeasurableSet C Γ) (hi : ∀ᵐ q ∂Γ.prod (noiseLaw P), (move P q ∈ C ↔ q.1 ∈ C))
    {N r : AuxiliaryField × T → ℝ} (hN : AEMeasurable N Γ) (φ : PlaneTest)
    (hr : ∀ᵐ q ∂Γ.prod (noiseLaw P), q.1 ∈ C → N (move P q) = r q.1 + q.2 φ) :
    ∫ x in C, cis (N x) ∂Γ = ∫ x in C, charGaussian (r x) (greenCov (points D) φ φ) ∂Γ := by
  have hc : AEStronglyMeasurable (C.indicator fun x => cis (N x)) Γ :=
    ((Lib.N27_1Fin.cis_cont.measurable.comp_aemeasurable hN).aestronglyMeasurable).indicator₀ hC
  have h1 : ∫ x, C.indicator (fun x => cis (N x)) x ∂Γ =
      ∫ q, C.indicator (fun x => cis (N x)) (move P q) ∂Γ.prod (noiseLaw P) := by
    conv_lhs => rw [← hm]
    refine integral_map (measurable_moveMark P).aemeasurable ?_
    rw [hm]; exact hc
  have h2 : ∫ q, C.indicator (fun x => cis (N x)) (move P q) ∂Γ.prod (noiseLaw P) =
      ∫ q, C.indicator (fun x => cis (r x)) q.1 * cis (q.2 φ) ∂Γ.prod (noiseLaw P) := by
    refine integral_congr_ae ?_
    filter_upwards [hi, hr] with q a b
    by_cases hq : q.1 ∈ C
    · rw [indicator_of_mem hq, indicator_of_mem (a.2 hq), b hq, cis_add']
    · rw [indicator_of_notMem hq, indicator_of_notMem fun h => hq (a.1 h), zero_mul]
  rw [← integral_indicator₀ hC, h1, h2,
    integral_prod_mul (C.indicator fun x => cis (r x)) (fun z : PlaneField => cis (z φ)),
    noise_char, ← integral_indicator₀ hC, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ C
  · simp only [indicator_of_mem hx]; exact cis_zero_char _ _
  · simp only [indicator_of_notMem hx, zero_mul]

end CriticalFK.P1305
