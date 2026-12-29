import CriticalFK.P612CountKernel

/-! P795: the kernel of the counted loops together with their base point. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P795
open S49 ST3

/-- The counting kernel with its base point. -/
def baseKernel {W : Window} {N : Set (LoopCollection × Loop)} (hN : Measurable (S49.counting N)) :
    Kernel (Fld W × LoopCollection) ((Fld W × LoopCollection) × Loop) :=
  (Kernel.deterministic id measurable_id) ×ₖ ((P612.countKernel hN).comap Prod.snd measurable_snd)

theorem baseKernel_apply {W : Window} {N : Set (LoopCollection × Loop)}
    (hN : Measurable (S49.counting N)) (x : Fld W × LoopCollection) :
    baseKernel hN x = (S49.counting N x.2).map (Prod.mk x) := by
  rw [baseKernel, Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod,
    Kernel.comap_apply]
  rfl

theorem measurable_base {W : Window} {N : Set (LoopCollection × Loop)}
    (hN : Measurable (S49.counting N)) :
    Measurable fun x : Fld W × LoopCollection => (S49.counting N x.2).map (Prod.mk x) := by
  have h := (baseKernel (W := W) hN).measurable
  rwa [show ⇑(baseKernel (W := W) hN) = _ from funext (baseKernel_apply hN)] at h

end CriticalFK.P795
