import CriticalFK.P626PlanDefs
import MoT.S34J1A

/-! P724, part 1: a critical length on a flat edge is a local matter. If the field restricted to a smaller window
with the same edge has a critical length, so has the field itself, and it is the same measure. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P724

theorem edge_extend {γ : ℝ} {U W : Window} (hWU : W ≤ U) {I : Set ℝ} (hI : FlatEdge W I) (hU : FlatEdge U I)
    {f : Fld U} (H : Sk03.EdgeGood γ I (restrictField W f)) : Sk03.EdgeGood γ I f := by
  have hE : S03A1B.EdgeEvent γ I f := S03A2.edge_glue hU (W := fun _ => W) (B := fun _ => I) (fun _ => hWU)
    (fun _ => hI) (fun x hx => mem_iUnion.2 ⟨0, hx⟩) fun _ => ⟨H.lim, H.bands⟩
  refine ⟨hE.lim, hE.bands, fun x hx => ?_⟩
  obtain ⟨r, hr, hle, ht⟩ := H.test x hx
  refine ⟨r, hr, hle.trans hWU, ?_⟩
  rwa [S03S2.rest_rest hle hWU] at ht

theorem cg_extend {U W : Window} (hWU : W ≤ U) {I : Set ℝ} (hI : FlatEdge W I) (hU : FlatEdge U I)
    {f : Fld U} (H : P291.CG I (restrictField W f)) :
    P291.CG I f ∧ S04.boundaryCritical U I f = S04.boundaryCritical W I (restrictField W f) := by
  have hg : ∀ n, Sk03.EdgeGood (P291.sq n) I f := fun n => edge_extend hWU hI hU (H.good n)
  have hl := P62.Boundary.glue_limits (h := f) (a := P291.sq) (W := fun _ => W) (J := fun _ => I)
    (μ := fun _ => S04.boundaryCritical W I (restrictField W f)) hU.1 (fun _ => hWU) (fun _ => hI)
    (fun x hx => mem_iUnion.2 ⟨0, hx⟩) (fun n => (P291.sq_mem n).2) (fun n => ⟨(hg n).lim, (hg n).bands⟩)
    (fun _ n => H.event n) (fun _ => H.spec hI.1)
  have hC : P291.CG I f := ⟨hg, _, hl⟩
  refine ⟨hC, ?_⟩
  have h1 := P62.Boundary.limit_restrict hWU hI subset_rfl (hC.spec hU.1) hC.event
  have h2 := P291.crit_eq hI.1 h1
  rw [h2]
  exact (Measure.restrict_eq_self_of_ae_mem
    (by simpa using measure_eq_zero_iff_ae_notMem.1 (hC.spec hU.1).1)).symm

end CriticalFK.P724
