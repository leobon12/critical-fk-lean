import CriticalFK.P02DomainCovariance
import CriticalFK.P02ConformalPatches
import CriticalFK.P02LocalCover
import CriticalFK.S02StatementsScales
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Normed.Module.Connected

/-! Fixed conformal covariance on arbitrary windows. A countable cover by
small target disks reduces the law transfer to Greenian conformal patches;
locality of curve lengths supplies the global equality. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open SupercriticalConformalCovariance
namespace CriticalFK.P02

theorem conformal_covariance_of_core
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : MetricRule) (hM : LocalMetricCore ξ D M) :
    FixedConformalCovariance M := by
  intro U V φ hφ Ω _ P _ h hac
  have hgac := locallyAC_conformal hφ P h hac
  choose r hr hsub μ hprob hGFF hAC using (fun z : V => hac.2 z z.2)
  let W (z : V) := disk z (r z)
  have hWV (z : V) : W z ≤ V := Metric.ball_subset_closedBall.trans (hsub z)
  let A (z : V) := preimageWindow hφ (W z)
  have hAU (z : V) : A z ≤ U := preimageWindow_le hφ _
  have hψ (z : V) : IsConformalBijection φ (A z) (W z) := conformal_preimageWindow hφ (hWV z)
  have hpatch (z : V) : ∀ᵐ ω ∂P, ∀ x y : A z,
      internalDistance (M U (confPullbackField 2 hφ (h ω)))
        {u | u.1 ∈ (A z : Set ℂ)} ⟨x, hAU z x.2⟩ ⟨y, hAU z y.2⟩ =
      internalDistance (M V (h ω)) {v | v.1 ∈ (W z : Set ℂ)}
        ⟨φ x, hφ.2.mapsTo (hAU z x.2)⟩ ⟨φ y, hφ.2.mapsTo (hAU z y.2)⟩ := by
    letI : IsProbabilityMeasure (μ z) := hprob z
    have hconn : IsConnected (W z : Set ℂ) := Metric.isConnected_ball (hr z)
    have he := ac_patch_covariance ξ D hD M hM
      (connected_preimageWindow hφ (hWV z) hconn) hconn
      (GPull.isGreenian_of_conf (hψ z) (disk_greenian _ _)) (disk_greenian _ _)
      (hψ z) P (fun ω => restrictField (W z) (h ω))
      ((IGBlueprint.Lib.N2_3R.measurable_restrictField (hWV z)).comp hac.1)
      (μ z) (hGFF z) (hAC z)
    filter_upwards [he, hM.restriction P U (A z) (hAU z) _ hgac,
      hM.restriction P V (W z) (hWV z) h hac] with ω he hu hv
    intro x y
    rw [hu, confPullbackField_restrict 2 hφ (hAU z) (hWV z) (hψ z), he]
    exact (hv ⟨φ x, (hψ z).2.mapsTo x.2⟩ ⟨φ y, (hψ z).2.mapsTo y.2⟩).symm
  have hcover : (V : Set ℂ) ⊆ ⋃ z : V, (W z : Set ℂ) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr ⟨y, hy⟩)⟩
  obtain ⟨J, hJ, hJcover⟩ := (HereditarilyLindelofSpace.isLindelof (V : Set ℂ)).elim_countable_subcover
    (fun z : V => (W z : Set ℂ)) (fun z => (W z).isOpen) hcover
  letI : Countable J := hJ.to_subtype
  have hall : ∀ᵐ ω ∂P, ∀ j : J, ∀ x y : A j.1,
      internalDistance (M U (confPullbackField 2 hφ (h ω)))
        {u | u.1 ∈ (A j.1 : Set ℂ)} ⟨x, hAU j.1 x.2⟩ ⟨y, hAU j.1 y.2⟩ =
      internalDistance (M V (h ω)) {v | v.1 ∈ (W j.1 : Set ℂ)}
        ⟨φ x, hφ.2.mapsTo (hAU j.1 x.2)⟩ ⟨φ y, hφ.2.mapsTo (hAU j.1 y.2)⟩ :=
    ae_all_iff.mpr (fun j => hpatch j.1)
  filter_upwards [hall, hM.local_length P U _ hgac, hM.local_length P V h hac]
    with ω hω hd he
  have hlocal := distance_eq_of_internal_cover _ _ hd he (conformalHomeomorph hφ)
    (fun j : J => {u : U | u.1 ∈ (A j.1 : Set ℂ)})
    (fun j : J => {v : V | v.1 ∈ (W j.1 : Set ℂ)})
    (fun j => (A j.1).isOpen.preimage continuous_subtype_val)
    (fun j => (W j.1).isOpen.preimage continuous_subtype_val)
    (by
      intro x
      obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (hJcover (hφ.2.mapsTo x.2))
      exact ⟨⟨j, hj⟩, ⟨x.2, hx⟩⟩)
    (fun j _ hx => hx.2)
    (by
      intro j x hx y hy
      exact hω j ⟨x, hx⟩ ⟨y, hy⟩)
  exact fun x y => (hlocal x y).symm

theorem conformal_covariance_of_local_system
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : MetricRule) (hM : LocalMetricSystem ξ D M) :
    FixedConformalCovariance M :=
  conformal_covariance_of_core ξ D hD M hM.core

/-- Only earlier named skeleton statements are hypotheses. -/
theorem P2_14_of_L2_10 (h210 : S02.L2_10) : S02.P2_14 := by
  intro ξ D hD
  exact conformal_covariance_of_local_system ξ D hD _ (h210.2 ξ D hD).1

end CriticalFK.P02
