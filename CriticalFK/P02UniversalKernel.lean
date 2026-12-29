import CriticalFK.P02UniversalInput
import CriticalFK.P02ContinuousKernel
import IGBlueprint.Lib.N25_2Pin

/-! Continuous distance kernels fixed before any field law. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

theorem exists_universal_homogeneous_kernel
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (U : Window) (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1) :
    ∃ F : Fld U → Distance U, Measurable F ∧
      (∀ η c p, F (shift η c) p = ENNReal.ofReal (Real.exp ((ξ : ℝ) * c)) * F η p) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P →
        ∀ᵐ ω ∂P, ∀ p : U × U, F (LQGMetric.restrictTo U (h ω)) p =
          (D (h ω)).internal U p := by
  obtain ⟨F, hF, he⟩ := reference_universal_locality ξ D hD U
  obtain ⟨G, hG, hGF⟩ := exists_continuous_kernel_version U F hF
  refine ⟨homogeneousDistanceKernel (ξ : ℝ) ρ G,
    measurable_homogeneousDistanceKernel _ _ _ hG,
    homogeneousDistanceKernel_shift _ _ hρ _, fun {Ω _} P _ h hh => ?_⟩
  let a : Ω → ℝ := fun ω => (LQGMetric.restrictTo U (h ω)) ρ
  have ha : Measurable a :=
    (LQGMetric.measurable_distOn_apply ρ).comp ((LQGMetric.measurable_restrictTo U).comp hh.1)
  let g : Ω → LQGMetric.DistC := fun ω => LQGMetric.addConst (h ω) (-a ω)
  have hg : LQGMetric.IsGFFPlusCont g P :=
    SupercriticalLQGUniqueness.Uniqueness.Toolkit.LocalEvents.isGFFPlusCont_addConst hh ha.neg
  have hs := SupercriticalLQGUniqueness.Uniqueness.Positivity.Witnesses.ae_internal_addConst_eq_mul
    P g hg ξ 2 D (critical_isWeak ξ D hD) a
  filter_upwards [he P g hg, hs, reference_continuous_internal ξ D hD P g hg]
    with ω heω hsω hc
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

/-- Empty windows have a unique distance code; nonempty windows use a unit test. -/
theorem exists_universal_window_kernel
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D) (U : Window) :
    ∃ F : Fld U → Distance U, Measurable F ∧
      (∀ η c p, F (shift η c) p = ENNReal.ofReal (Real.exp ((ξ : ℝ) * c)) * F η p) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P →
        ∀ᵐ ω ∂P, ∀ p : U × U, F (LQGMetric.restrictTo U (h ω)) p =
          (D (h ω)).internal U p := by
  classical
  by_cases hU : (U : Set ℂ).Nonempty
  · obtain ⟨ρ, hρ⟩ := IGBlueprint.Lib.N25_2Pin.exists_mass_one (V := U) hU
    exact exists_universal_homogeneous_kernel ξ D hD U ρ hρ
  · have he : IsEmpty U := ⟨fun x => hU ⟨x.1, x.2⟩⟩
    exact ⟨fun _ => 0, measurable_const, fun _ _ p => isEmptyElim p.1,
      fun {Ω _} P _ h hh => Filter.Eventually.of_forall fun _ p => isEmptyElim p.1⟩

end CriticalFK.P02
