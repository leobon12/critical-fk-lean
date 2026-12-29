import CriticalFK.P02PastedReference
import CriticalFK.P02MetricCore

/-! The measurable local metric and all-window pasting, before the coordinate
and smooth-weight laws are added. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

theorem pastedRule_core (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    {R : MetricRule} (hR : ReferenceKernels ξ D R)
    {C : PatchTests} (hC : PatchCertificates R C) :
    LocalMetricCore ξ D (pastedRule hC) where
  measurable := measurable_pastedRule hC hR.measurable
  homogeneous U η c x y := pastedRule_shift hC ξ hR.homogeneous U η c (x, y)
  reference := pastedRule_reference hC ξ D hD hR
  local_length := ae_pastedRule_geometry hC
  restriction P _ U V hVU h hh := by
    filter_upwards [ae_certificateBasis hC.disks P U h hh] with ω hω x y
    exact pastedRule_restriction hC hVU (h ω) hω.self_cover (hω.cover hVU) x y

theorem exists_localMetricCore (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D) :
    ∃ M : MetricRule, LocalMetricCore ξ D M ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (U : Window) (h : Ω → Fld U), LocallyAC U P h →
        ∀ᵐ ω ∂P, ∀ V : Window, V ≤ U → ∀ x y : V,
          M V (restrictField V (h ω)) (x, y) = chainDistance M (restrictField V (h ω)) x y) := by
  obtain ⟨R, hR⟩ := exists_reference_kernels ξ D hD
  obtain ⟨C, hC⟩ := exists_patch_certificates ξ D hD R hR
  exact ⟨pastedRule hC, pastedRule_core ξ D hD hR hC,
    ae_pastedRule_simultaneous_pasting hC⟩

end CriticalFK.P02
