import CriticalFK.P607Mark
import CriticalFK.P467Base

/-! P607: transferring pointwise coverage to an independent area mark. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P607
open S44 S49

theorem ae_mark_of_fibers {R : MDuo → Prop} (mR : MeasurableSet {p | R p})
    (hR : ∀ᵐ h ∂S41.D2, ∀ᵐ z ∂S41.area 2 h,
      ∀ᵐ ψ ∂gffLaw hWin (fun _ => 0), R ((h,ψ),z)) :
    ∀ᵐ p ∂markedLaw, R p := by
  apply P91.ae_graph areaKernel mR
  have mE : MeasurableSet {x : Duo | ∀ᵐ z ∂S41.area 2 x.1, R (x,z)} := by
    change MeasurableSet {x : Duo | areaKernel x {z | ¬ R (x,z)} = 0}
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left mR.compl) measurable_const
  apply (Measure.ae_prod_iff_ae_ae mE).2
  filter_upwards [hR] with h hh
  letI : SFinite (S41.area 2 h) := by
    change SFinite (areaKernel (h,0))
    infer_instance
  exact (Measure.ae_ae_comm (p := fun ψ z => R ((h,ψ),z))
    (mR.preimage (show Measurable (fun q : HField × ℂ => ((h,q.1),q.2)) from
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd))).2 hh

theorem ae_mark_of_points {R : MDuo → Prop} (mR : MeasurableSet {p | R p})
    (hR : ∀ᵐ h ∂S41.D2, ∀ z ∈ H,
      ∀ᵐ ψ ∂gffLaw hWin (fun _ => 0), R ((h,ψ),z)) :
    ∀ᵐ p ∂markedLaw, R p := by
  apply ae_mark_of_fibers mR
  filter_upwards [hR] with h hh
  have hs : ∀ᵐ z ∂S41.area 2 h, z ∈ H := by
    rw [P291.area_two]
    exact ae_iff.2 (P47.criticalChaos_local h).1
  exact hs.mono fun z hz => hh z hz

end CriticalFK.P607
#print axioms CriticalFK.P607.ae_mark_of_points
