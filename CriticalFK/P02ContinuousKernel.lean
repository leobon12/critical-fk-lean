import CriticalFK.P02ContinuousInternal
import CriticalFK.P02DistanceCode
import CriticalFK.P02LocalKernel

/-! All-height locality kernels with values in the compact-open Borel space. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

variable {U : Window}

/-- Multiplication by a positive finite constant is continuous on extended distances. -/
def scaleDistance (a : ℝ) (d : Distance U) : Distance U :=
  ⟨fun p => ENNReal.ofReal (Real.exp a) * d p,
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp d.continuous⟩

def homogeneousDistanceKernel (ξ : ℝ) (ρ : Test U) (F : Fld U → Distance U)
    (h : Fld U) : Distance U := scaleDistance (ξ * h ρ) (F (centered ρ h))

theorem measurable_homogeneousDistanceKernel (ξ : ℝ) (ρ : Test U)
    (F : Fld U → Distance U) (hF : Measurable F) :
    Measurable (homogeneousDistanceKernel ξ ρ F) := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  exact ((Real.measurable_exp.comp
    (measurable_const.mul (LQGMetric.measurable_distOn_apply ρ))).ennreal_ofReal).mul
    (((ContinuousMap.measurable_eval p).comp hF).comp (measurable_centered ρ))

theorem homogeneousDistanceKernel_shift (ξ : ℝ) (ρ : Test U)
    (hρ : (∫ z : ℂ, ρ z) = 1) (F : Fld U → Distance U)
    (h : Fld U) (c : ℝ) (p : U × U) :
    homogeneousDistanceKernel ξ ρ F (shift h c) p =
      ENNReal.ofReal (Real.exp (ξ * c)) * homogeneousDistanceKernel ξ ρ F h p :=
  homogeneousKernel_shift ξ ρ hρ (fun h => F h) h c p

/-- Locality in the continuous-code Borel space, with exact homogeneity on every
input. The law is specified before selecting this kernel. -/
theorem exists_homogeneous_continuous_kernel
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : LQGMetric.IsGFFPlusCont h P)
    (U : Window) (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1) :
    ∃ F : Fld U → Distance U, Measurable F ∧
      (∀ η c p, F (shift η c) p = ENNReal.ofReal (Real.exp ((ξ : ℝ) * c)) * F η p) ∧
      ∀ᵐ ω ∂P, ∀ p : U × U, F (LQGMetric.restrictTo U (h ω)) p =
        (D (h ω)).internal U p := by
  let a : Ω → ℝ := fun ω => (LQGMetric.restrictTo U (h ω)) ρ
  have ha : Measurable a :=
    (LQGMetric.measurable_distOn_apply ρ).comp ((LQGMetric.measurable_restrictTo U).comp hh.1)
  let g : Ω → LQGMetric.DistC := fun ω => LQGMetric.addConst (h ω) (-a ω)
  have hg : LQGMetric.IsGFFPlusCont g P :=
    SupercriticalLQGUniqueness.Uniqueness.Toolkit.LocalEvents.isGFFPlusCont_addConst hh ha.neg
  obtain ⟨F, hF, he⟩ := reference_locality ξ D hD P g hg U
  obtain ⟨G, hG, hGF⟩ := exists_continuous_kernel_version U F hF
  refine ⟨homogeneousDistanceKernel (ξ : ℝ) ρ G,
    measurable_homogeneousDistanceKernel _ _ _ hG,
    homogeneousDistanceKernel_shift _ _ hρ _, ?_⟩
  have hs := SupercriticalLQGUniqueness.Uniqueness.Positivity.Witnesses.ae_internal_addConst_eq_mul
    P g hg ξ 2 D (critical_isWeak ξ D hD) a
  filter_upwards [he, hs, reference_continuous_internal ξ D hD P g hg] with ω heω hsω hc
  intro p
  have hgadd : LQGMetric.addConst (g ω) (a ω) = h ω := by
    simp only [g, LQGMetric.GFFLaw.addConst_addConst, neg_add_cancel,
      LQGMetric.GFFLaw.addConst_zero']
  have hscale := hsω U p
  rw [hgadd] at hscale
  change ENNReal.ofReal (Real.exp ((ξ : ℝ) * a ω)) *
    G (centered ρ (LQGMetric.restrictTo U (h ω))) p = _
  rw [centered_restrictTo, hGF _ (heω ▸ hc U), ← heω]
  exact hscale.symm

end CriticalFK.P02
