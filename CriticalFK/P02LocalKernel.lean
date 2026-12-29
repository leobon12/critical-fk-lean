import CriticalFK.P02Normalization
import CriticalFK.P02Reference
import SupercriticalLQGUniqueness.Uniqueness.Positivity.Witnesses.AX3
import SupercriticalLQGUniqueness.Uniqueness.Toolkit.LocalEvents.LocalEventToolkit

/-! The all-height local measurable kernel, proved before any topology claim.
Normalize the reference whole-plane field itself BEFORE applying strong locality.
The simultaneous Weyl axiom then restores every actual height. -/
noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

/-- A useful standalone part of L2.10. F has exact homogeneity on EVERY input,
not merely a separate null event for each c. Its reference agreement is equality
of whole internal distance functions. No field-density or topology input is used. -/
theorem exists_homogeneous_local_kernel
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : LQGMetric.IsGFFPlusCont h P)
    (U : Window) (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1) :
    ∃ F : Fld U → U × U → ℝ≥0∞,
      Measurable F ∧
      (∀ η c p, F (shift η c) p = ENNReal.ofReal (Real.exp ((ξ : ℝ) * c)) * F η p) ∧
      ∀ᵐ ω ∂P, (D (h ω)).internal U = F (LQGMetric.restrictTo U (h ω)) := by
  let a : Ω → ℝ := fun ω => (LQGMetric.restrictTo U (h ω)) ρ
  have ha : Measurable a :=
    (LQGMetric.measurable_distOn_apply ρ).comp ((LQGMetric.measurable_restrictTo U).comp hh.1)
  let g : Ω → LQGMetric.DistC := fun ω => LQGMetric.addConst (h ω) (-a ω)
  have hg : LQGMetric.IsGFFPlusCont g P :=
    SupercriticalLQGUniqueness.Uniqueness.Toolkit.LocalEvents.isGFFPlusCont_addConst hh ha.neg
  obtain ⟨F, hF, he⟩ := reference_locality ξ D hD P g hg U
  refine ⟨homogeneousKernel (ξ : ℝ) ρ F, measurable_homogeneousKernel _ _ _ hF,
    homogeneousKernel_shift _ _ hρ _, ?_⟩
  have hs := SupercriticalLQGUniqueness.Uniqueness.Positivity.Witnesses.ae_internal_addConst_eq_mul
    P g hg ξ 2 D (critical_isWeak ξ D hD) a
  filter_upwards [he, hs] with ω hω hsω
  funext p
  have hgadd : LQGMetric.addConst (g ω) (a ω) = h ω := by
    simp only [g, LQGMetric.GFFLaw.addConst_addConst, neg_add_cancel,
      LQGMetric.GFFLaw.addConst_zero']
  have hscale := hsω U p
  rw [hgadd] at hscale
  rw [hscale, hω]
  exact congrArg (fun q => ENNReal.ofReal (Real.exp ((ξ : ℝ) * a ω)) * F q p)
    (centered_restrictTo ρ (h ω)).symm

/-- The same kernel agrees with D on the entire real-height orbit of almost
every reference restriction. In particular any field-dependent height is allowed. -/
theorem exists_homogeneous_local_kernel_orbit
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : LQGMetric.IsGFFPlusCont h P)
    (U : Window) (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1) :
    ∃ F : Fld U → U × U → ℝ≥0∞,
      Measurable F ∧
      (∀ η c p, F (shift η c) p = ENNReal.ofReal (Real.exp ((ξ : ℝ) * c)) * F η p) ∧
      ∀ᵐ ω ∂P, ∀ c : ℝ, ∀ p : U × U,
        F (shift (LQGMetric.restrictTo U (h ω)) c) p =
          (D (LQGMetric.addConst (h ω) c)).internal U p := by
  obtain ⟨F, hF, hFs, hFe⟩ := exists_homogeneous_local_kernel ξ D hD P h hh U ρ hρ
  refine ⟨F, hF, hFs, ?_⟩
  filter_upwards [hFe, reference_all_constants ξ D hD P h hh] with ω hFeω hshift
  intro c p
  rw [hFs, ← hFeω]
  exact (SupercriticalLQGUniqueness.Uniqueness.Positivity.Witnesses.internal_eq_mul_of_dist_scale
    (D (h ω)) (D (LQGMetric.addConst (h ω) c)) _
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top (hshift c) U p).symm

end CriticalFK.P02
