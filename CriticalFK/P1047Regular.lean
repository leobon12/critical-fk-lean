import CriticalFK.P1047Circle
import CriticalFK.P626PlanDefs
import CriticalFK.P625Collar

/-! P1047, part 4: the rooted chart of a good half-plane field is regular. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P1047
open S49 S04 P625 P88 P468 P626

theorem boundaryGood_uncayley {h : HField} (hh : CriticalBoundaryFull2 h) :
    BoundaryGood (chg 2 pWin S04.uncayley h) := by
  have H : P625.Collar 0 id := ⟨⟨le_refl _, zero_lt_one⟩, differentiableOn_id,
    continuousOn_id, injOn_id _, fun _ hz => hz, image_id _⟩
  let a := rotation ((id : ℂ → ℂ) (-1)) H.cut_norm
  have hk : CriticalBoundaryFull2 (moved 2 a h) := critical_boundary_full_moved hh a
  have hg := (P291.cg_chart (flat_half isOpen_univ) hk.1.1
    (circle_edge (flat_slab H.radius.2) H.aligned_conf
      (fun _ hx => H.aligned_cont hx) (fun _ hx => H.aligned_boundary hx))).1
  rw [← H.field_aligned] at hg
  have hid : chg 2 (ringWin 0) id (diskP h) = diskP h := chg_id _ _
  rw [hid] at hg
  exact hg

theorem regular_rooted {h : HField} (F : P467.Fit h) (hh : CriticalBoundaryFull2 h)
    {w : ℂ} (hw : w ∈ H) : RegularLength (chg 2 pWin (rootH w) h) := by
  have hp := fit_rooted_perim F hh hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hf : chg 2 pWin (rootH w) h = chg 2 pWin S04.uncayley
        (moved 2 (P607.fromPoint (S04.cayley w) (P88.cayley_lt hw)) h) := by
      rw [← P601.centered_half h, P607.fromPoint_zero, P607.fromPoint_root,
        P607.centered_half 2 h hw]
    rw [hf]
    exact boundaryGood_uncayley (critical_boundary_full_moved hh _)
  · rw [hp]; exact (fit_total F).1
  · rw [hp]; exact (fit_total F).2
  · rw [hp]; exact fit_rooted_circle F hh hw

end CriticalFK.P1047
