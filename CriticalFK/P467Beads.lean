import CriticalFK.P467Nest
import CriticalFK.P467First

/-! P467, part 25: **`S44.Q14_beads`**. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

theorem Q14_beads_of (c2 : CriticalFK.S41.C2) : CriticalFK.S44.Q14_beads := by
  have c1 := c1_holds
  have ok : ∀ᵐ x ∂duoLaw, TreeOK x := tree_ok c1 c2
  refine ⟨ok.mono fun x h s σ v hv => ?_, fun n => ?_, fun n S S' hS hS' F F' G hG hF => ?_⟩
  · have := bead_mb h s σ
    rw [hv] at this
    exact (h s σ (nd v) this.symm).goodNode
  · exact ⟨fun x s => (ns (DD (n + 1) x) s).upToLevel n, (measurable_nsUp n).comp (measurable_DD _),
      ok.mono fun x h => lensUpTo_eq h (Nat.le_succ n) n.succ_ne_zero⟩
  · have h := level_test (levs c1 c2 n.succ_ne_zero) (F := F) (F' := F') (fun j => ⟨(hF j).1, (hF j).2.1⟩) (fun j => (hF j).2.2) (S := S) (S' := S')
      (fun j hj => by simp only [Act, ite_true]; exact hS j hj)
      (fun j hj => by simp only [Act, Bool.false_eq_true, ite_false]; exact ⟨(hS' j hj).1, Nat.lt_succ_of_le (hS' j hj).2⟩)
      (hG.comp (measurable_nsUp (n + 1)))
    refine Eq.trans (lintegral_congr_ae (ok.mono fun x hx => ?_)) (h.trans (lintegral_congr_ae (ok.mono fun x hx => ?_)))
    · simp only [Function.comp]
      rw [lensUpTo_eq hx le_rfl n.succ_ne_zero, Finset.prod_congr rfl fun j _ => (FF_bead (F := F) (F' := F') hx j.1 j.2).symm,
        Finset.prod_congr rfl fun j hj => (FF_cell (F := F) (F' := F') hx j.1 (hS' j hj).1).symm]
    · simp only [Function.comp]
      rw [lensUpTo_eq hx le_rfl n.succ_ne_zero, Finset.prod_congr rfl fun j hj => KK_bead (F := F) (F' := F') hx j.1 (σ := j.2) fun e => by
          have := hS j hj; rw [e] at this; simp at this,
        Finset.prod_congr rfl fun j hj => KK_cell (F := F) (F' := F') hx j.1 (hS' j hj).1]
      congr 2
      exact Finset.prod_congr rfl fun j hj => by rw [hS j hj]

end CriticalFK.P467
