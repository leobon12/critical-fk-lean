import CriticalFK.P38ConformalField
import CriticalFK.P25Chart
import MoT.S05M2C
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N21_2PullRestrict

/-! A canonical half-plane chart in a random component, with a jointly
measurable scalar field pullback. These charts read physical boundary
heights without a choice of independent labels. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open SupercriticalConformalCovariance
open scoped Classical

namespace CriticalFK.P38
open MoT.S05M2 QuantumZipper.CA

def boundaryChart (U : Window) (z : ℂ) : ℂ → ℂ :=
  rmap U z ∘ cayley

theorem cayley_conformal :
    IsConformalBijection cayley (points hWin) (ball 0 1) :=
  ⟨fun _z hz => (differentiableAt_cayley (Lib.HydroBdry.mem_H_ne hz)).differentiableWithinAt,
    bijOn_cayley_H⟩

theorem boundaryChart_conformal {U : Window} {z : ℂ} (h : Disky U z) :
    IsConformalBijection (boundaryChart U z) (points hWin) (points (cpt U z)) :=
  ⟨(rmap_norm h).1.1.comp cayley_conformal.1 cayley_conformal.2.mapsTo,
    (rmap_norm h).1.2.comp cayley_conformal.2⟩

theorem boundedDisk_component {U : Window} (hU : S43.BoundedDisk U)
    {z : ℂ} (hz : z ∈ points U) : cpt U z = U := by
  obtain ⟨f, hf⟩ := P25.exists_chart hU
  have hc : IsConnected (points U) := by
    rw [← hf.2.image_eq]
    have hH : IsConnected (points hWin) :=
      (convex_halfSpace_im_gt (0 : ℝ)).isConnected ⟨Complex.I, by
        change 0 < Complex.I.im
        norm_num⟩
    exact hH.image _ hf.1.continuousOn
  apply TopologicalSpace.Opens.ext
  exact (connectedComponentIn_subset _ _).antisymm
    (hc.isPreconnected.subset_connectedComponentIn hz subset_rfl)

theorem boundedDisk_disky {U : Window} (hU : S43.BoundedDisk U)
    {z : ℂ} (hz : z ∈ points U) : Disky U z := by
  obtain ⟨f, hf⟩ := P25.exists_chart hU
  refine ⟨hz, ?_, ?_⟩
  · rw [boundedDisk_component hU hz]
    exact InteractingSLE.isSimplyConnected_of_isConformalBijection
      QuantumZipper.isOpen_H hf InteractingSLE.isSimplyConnected_H
  · rw [boundedDisk_component hU hz]
    intro he
    exact NoncompactSpace.noncompact_univ (X := ℂ)
      (isCompact_of_isClosed_isBounded isClosed_univ (he ▸ hU.2))

theorem boundaryChart_disk {U : Window} (hU : S43.BoundedDisk U)
    {z : ℂ} (hz : z ∈ points U) :
    IsConformalBijection (boundaryChart U z) (points hWin) (points U) := by
  simpa only [boundedDisk_component hU hz] using
    boundaryChart_conformal (boundedDisk_disky hU hz)

/-- Only the domains in which the chart is a genuine embedding are used
in the varying-domain measurability theorem. -/
abbrev ChartDomain (V : Window) (z : ℂ) := {U : Window // U ≤ V ∧ Disky U z}

theorem measurable_boundaryChart_pull (V : Window) (z : ℂ) :
    Measurable (fun p : ChartDomain V z × Fld V =>
      pullAdd hWin (boundaryChart p.1.val z) (fun _ => 0) p.2) := by
  let F (U : ChartDomain V z) := boundaryChart U.val z
  let G (U : ChartDomain V z) := cayleyInv ∘ rinv U.val z
  have hc (U : ChartDomain V z) := boundaryChart_conformal U.property.2
  apply Lib.N4_6FieldRandom.measurable_pullAdd_family
    (F := F) (G := G) (fun U => (hc U).1) (fun U => (hc U).2.injOn)
    (fun U w hw => U.property.1 (cpt_sub _ _ ((hc U).2.mapsTo hw)))
    (fun _ => continuousOn_const)
  · intro U w hw
    change cayleyInv (rinv U.val z (MoT.S05M2.rmap U.val z (QuantumZipper.CA.cayley w))) = w
    rw [(rinv_props U.property.2).2.1 _ (cayley_conformal.2.mapsTo hw)]
    exact cayleyInv_cayley (Lib.HydroBdry.mem_H_ne hw)
  · intro w
    have he : {U : ChartDomain V z | w ∈ F U '' points hWin} =
        {U : ChartDomain V z | w ∈ points (cpt U.val z)} := by
      ext U
      change w ∈ boundaryChart U.val z '' points hWin ↔ _
      rw [(hc U).2.image_eq]
      rfl
    rw [he]
    exact ((meas_cpt.comp (measurable_subtype_coe.prodMk measurable_const)).prodMk
      measurable_const) meas_mem
  · intro w
    have hm : Measurable (fun U : ChartDomain V z => rinv U.val z w) :=
      meas_rinv'.comp ((measurable_subtype_coe.prodMk measurable_const).prodMk measurable_const)
    change Measurable (fun U : ChartDomain V z => cayleyInv (rinv U.val z w))
    unfold cayleyInv
    fun_prop
  · exact measurable_const

theorem boundaryChart_pull_restrict {V U : Window} (hUV : U ≤ V)
    {z : ℂ} (hz : Disky U z) (k : Fld V) :
    pullAdd hWin (boundaryChart U z) (fun _ => 0) (restrictField U k) =
      pullAdd hWin (boundaryChart U z) (fun _ => 0) k := by
  have hf := boundaryChart_conformal hz
  have hm : MapsTo (boundaryChart U z) (points hWin) (points U) :=
    fun w hw => cpt_sub U z (hf.2.mapsTo hw)
  rw [← Lib.N21_2.pullAdd_id_restrict hUV,
    Lib.N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _)
      (show MapsTo id (points U) (points V) from hUV) continuousOn_const
      hf.1 hf.2.injOn hm continuousOn_const]
  simp only [Function.id_comp, zero_add]

#print axioms boundedDisk_disky
#print axioms measurable_boundaryChart_pull
#print axioms boundaryChart_pull_restrict

end CriticalFK.P38
