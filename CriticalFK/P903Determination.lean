import CriticalFK.P607Charts
import CriticalFK.P613FieldTransport
import CriticalFK.P107Geo

/-! The pointed punctured-disk reading determines a regular strip field. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P903
open S49

/-- Equality of the punctured rooted readings determines the strip fields.
Pull back to the whole disk, remove its missing singleton using the Sobolev
bounds, and use the surjective conformal chart to recover the original fields. -/
theorem rooted_determination {z : ℂ} (hz : ‖z‖ < 1)
    {h k : S04.StripField} (hh : NegSobolev (1 / 8) h)
    (hk : NegSobolev (1 / 8) k)
    (he : chg 2 pWin (fun u => Complex.log (S04.uncayley (rootMap z u))) h =
      chg 2 pWin (fun u => Complex.log (S04.uncayley (rootMap z u))) k) : h = k := by
  let F := fun u => Complex.log (S04.uncayley (rootMap z u))
  have hr : Conf (rootMap z) dWin dWin := by
    rw [show rootMap z = S04.autMap (P607.fromPoint z hz) from
      (funext (P607.fromPoint_map hz)).symm]
    exact P88.conf_aut _
  have hF : Conf F dWin quantumStrip := P107.conf_expand.comp hr
  have him : F '' points dWin = points quantumStrip := by
    apply Subset.antisymm (image_subset_iff.2 hF.maps)
    intro w hw
    have hcw := P107.conf_compactify.maps hw
    refine ⟨S04.autMap (P607.toPoint z hz) (S04.compactify w),
      (P88.conf_aut _).maps hcw, ?_⟩
    change Complex.log (S04.uncayley (rootMap z
      (S04.autMap (P607.toPoint z hz) (S04.compactify w)))) = w
    rw [← P607.fromPoint_map hz, P607.fromPoint,
      P88.autI_autMap _ (P88.mem_disk.1 hcw).le]
    exact P107.expand_compactify hw
  apply P613.chg_injective hF him 2
  have ht : S15O1.IsThin dWin ({0} : Set ℂ) := by
    refine ⟨dWin.isOpen.sdiff isClosed_singleton, ?_⟩
    refine (dimH_mono inter_subset_right).trans_lt ?_
    rw [dimH_singleton]
    exact ENNReal.ofReal_pos.2 (by norm_num)
  have hw : win (points dWin \ ({0} : Set ℂ)) = pWin := by
    congr 1
    ext u
    simp [P88.mem_disk, ring, norm_pos_iff, and_comm]
  apply S15O1.field_unique ht
    (S15O3.chg_neg 2 hF (by norm_num) (by norm_num) hk)
    (S15O3.chg_neg 2 hF (by norm_num) (by norm_num) hh)
  rw [hw, S03S2.rest_chg 2 hF P603.p_le_d, S03S2.rest_chg 2 hF P603.p_le_d]
  exact he

#print axioms rooted_determination
end CriticalFK.P903
