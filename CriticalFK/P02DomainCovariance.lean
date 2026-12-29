import CriticalFK.P02ConformalFields
import CriticalFK.P02Exhaustion
import CriticalFK.P02ReferenceCovariance
import CriticalFK.P02CovarianceTransfer
import GaussianLQG.LQG.Bridge.Basic

/-! The all-charge covariance theorem, transferred first to a domain realization
and then to any law absolutely continuous modulo constants on the entire patch. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open SupercriticalConformalCovariance
open scoped ENNReal
namespace CriticalFK.P02

variable {U V : Window} {φ : ℂ → ℂ}

def pullDistance (hφ : IsConformalBijection φ U V) (d : Distance V) : Distance U :=
  d.comp ((Root.mapsToCM hφ).prodMap (Root.mapsToCM hφ))

theorem measurable_pullDistance (hφ : IsConformalBijection φ U V) :
    Measurable (pullDistance hφ) := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  exact fun p => ContinuousMap.measurable_eval _

theorem domain_covariance
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : MetricRule) (hM : LocalMetricCore ξ D M)
    (hU : IsConnected (U : Set ℂ)) (hV : IsConnected (V : Set ℂ))
    (hGU : IsGreenian U) (hGV : IsGreenian V)
    (hφ : IsConformalBijection φ U V)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld V) (hac : LocallyAC V P h)
    (h₀ : Ω → LQGMetric.DistC) (f : Ω → C(V, ℝ))
    (hR : IsDomainRealization V P h h₀ f) :
    ∀ᵐ ω ∂P, M U (confPullbackField 2 hφ (h ω)) = pullDistance hφ (M V (h ω)) := by
  have hcov := reference_conformal_covariance ξ D hD U V hU hV hGU hGV φ hφ P h h₀ f hR
  obtain ⟨Ω', mΩ', P', π, g₀, k, hπ, hk⟩ := hcov.1
  letI : MeasurableSpace Ω' := mΩ'
  letI : IsProbabilityMeasure P' := Root.isProbabilityMeasure_of_measurePreserving hπ
  have hgac := locallyAC_comp P P' π hπ U
    (fun ω => confPullbackField 2 hφ (h ω)) (locallyAC_conformal hφ P h hac)
  have hhac := locallyAC_comp P P' π hπ V h hac
  have he : ∀ᵐ ω' ∂P', M U (confPullbackField 2 hφ (h (π ω'))) =
      pullDistance hφ (M V (h (π ω'))) := by
    filter_upwards [hcov.2 Ω' P' π hπ g₀ k hk,
      localMetric_eq_domainMetric ξ D hD M hM P' U _ hgac g₀ k hk,
      localMetric_eq_domainMetric ξ D hD M hM P' V _ hhac (h₀ ∘ π) (f ∘ π)
        (Root.isDomainRealization_comp hπ hR)] with ω' hc hu hv
    apply ContinuousMap.ext
    intro p
    exact (hu p.1 p.2).trans ((hc p.1 p.2).symm.trans (hv _ _).symm)
  have hm1 := (hM.measurable U).comp ((Root.measurable_confPullbackField 2 hφ).comp hac.1)
  have hm2 := (measurable_pullDistance hφ).comp ((hM.measurable V).comp hac.1)
  rw [← hπ.map_eq]
  exact (ae_map_iff hπ.measurable.aemeasurable (measurableSet_eq_fun hm1 hm2)).mpr he

theorem wholePlane_patch_covariance
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : MetricRule) (hM : LocalMetricCore ξ D M)
    (hU : IsConnected (U : Set ℂ)) (hV : IsConnected (V : Set ℂ))
    (hGU : IsGreenian U) (hGV : IsGreenian V)
    (hφ : IsConformalBijection φ U V)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → LQGMetric.DistC) (hg : LQGMetric.IsWholePlaneGFF g P) :
    ∀ᵐ ω ∂P, M U (confPullbackField 2 hφ (LQGMetric.restrictTo V (g ω))) =
      pullDistance hφ (M V (LQGMetric.restrictTo V (g ω))) := by
  apply domain_covariance ξ D hD M hM hU hV hGU hGV hφ P
    (fun ω => LQGMetric.restrictTo V (g ω)) (locallyAC_wholePlane P g hg V) g (fun _ => 0)
  exact Domain.isDomainRealization_restrictTo V
    (GaussianLQG.isGFFPlusCont_of_isWholePlaneGFF hg)

theorem ac_patch_covariance
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : MetricRule) (hM : LocalMetricCore ξ D M)
    (hU : IsConnected (U : Set ℂ)) (hV : IsConnected (V : Set ℂ))
    (hGU : IsGreenian U) (hGV : IsGreenian V)
    (hφ : IsConformalBijection φ U V)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld V) (hh : Measurable h)
    (μ : Measure LQGMetric.DistC) [IsProbabilityMeasure μ]
    (hg : LQGMetric.IsWholePlaneGFF id μ)
    (hac : P.map (moduloConstants V ∘ h) ≪
      μ.map (moduloConstants V ∘ LQGMetric.restrictTo V)) :
    ∀ᵐ ω ∂P, ∀ x y : U, M U (confPullbackField 2 hφ (h ω)) (x, y) =
      pullDistance hφ (M V (h ω)) (x, y) := by
  obtain ⟨ρ, hρ⟩ := P40.exists_pin V hV.nonempty
  apply transfer_metric_identity (ξ : ℝ) ρ hρ
    (fun η => M U (confPullbackField 2 hφ η)) (fun η => pullDistance hφ (M V η))
    ((hM.measurable U).comp (Root.measurable_confPullbackField 2 hφ))
    ((measurable_pullDistance hφ).comp (hM.measurable V))
    (fun η c p => by rw [confPullbackField_shift]; exact hM.homogeneous _ _ _ _ _)
    (fun η c p => hM.homogeneous _ _ _ _ _) P μ h (LQGMetric.restrictTo V)
    hh (LQGMetric.measurable_restrictTo V) hac
  exact wholePlane_patch_covariance ξ D hD M hM hU hV hGU hGV hφ μ id hg

end CriticalFK.P02
