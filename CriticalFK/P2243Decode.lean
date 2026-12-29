import CriticalFK.P2243Slot
import CriticalFK.P2243Panel
import CriticalFK.P2243Reader
import CriticalFK.P2138Lists

/-! P2243, Way B: the reader of the head on one scene. The number of the local type shows the slot, the raw block the run r and the number L of the disks; the private tape at (L, (0,[],0)) is
(a + v)/(r + 1). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2243
open I01 P1856 P2051 P2138

/-- Slot of the head, from the number of the local type. -/
def slotOf (ν : ℕ) : Option ℕ := if h : ∃ q : LocalChartType, P1856.localNumber q = ν then headSlot h.choose.1 h.choose.2 else none
/-- Number of the disks of a raw block. -/
def rankOf (d : Data) : ℕ := d.2.2.2.2.length + (d.2.1.map List.length).sum
/-- First run of the chunk number n. -/
def runOf (d : Data) (n : ℕ) : ℕ := (((d.2.2.1)[n]?.map (·.2)).getD []).headD 0

/-- The reader of the head. -/
def decode (v : Data × BlockSeeds) : ℕ := ((slotOf v.1.1).map fun n => ⌊v.2 (rankOf v.1) showKey * ((runOf v.1 n : ℝ) + 1)⌋₊).getD 0

theorem slotOf_number (c : FiniteChartCode) (b : Fin c.blocks) : slotOf (P1856.localNumber ⟨c,b⟩) = headSlot c b := by
  have key : ∀ q : LocalChartType, P1856.localNumber q = P1856.localNumber ⟨c,b⟩ → headSlot q.1 q.2 = headSlot c b := fun q hq =>
    slot_same (q := q) (q' := ⟨c,b⟩) (P1856.sameLocal_of_number hq)
  have h : ∃ q : LocalChartType, P1856.localNumber q = P1856.localNumber ⟨c,b⟩ := ⟨_, rfl⟩
  unfold slotOf
  rw [dite_eq_left h]
  exact key _ h.choose_spec

/-- A reader of a discrete datum and of one coordinate which this datum names. -/
theorem tape_measurable {D : Type} [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] (rk : D → ℕ) (g : D → ℝ → ℕ) (hg : ∀ d, Measurable (g d)) :
    Measurable fun v : D × BlockSeeds => g v.1 (v.2 (rk v.1) showKey) := by
  refine measurable_from_prod_countable_right fun d => ?_
  exact (hg d).comp ((measurable_pi_apply showKey).comp (measurable_pi_apply (rk d)))

theorem decode_measurable : Measurable decode := by
  refine tape_measurable rankOf (fun d t => ((slotOf d.1).map fun n => ⌊t * ((runOf d n : ℝ) + 1)⌋₊).getD 0) fun d => ?_
  cases slotOf d.1 with
  | none => exact measurable_const
  | some n => exact Nat.measurable_floor.comp (measurable_id.mul_const _)

theorem disks_count {c : FiniteChartCode} {b : Fin c.blocks} (A : BlockAtom c b) (ν : ℕ) : (blockDisks A).length = rankOf (ν, flat A) := by
  unfold blockDisks rankOf flat
  rw [List.length_append, List.length_mergeSort, List.length_flatMap, List.length_ofFn, List.length_ofFn, List.map_ofFn, List.ofFn_eq_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.length_ofFn]

theorem run_eq {c : FiniteChartCode} {b : Fin c.blocks} (A : BlockAtom c b) (ν n : ℕ) : firstRun A n = runOf (ν, flat A) n := by
  unfold firstRun runOf flat
  simp only [List.getElem?_ofFn]
  split_ifs <;> rfl

end CriticalFK.P2243
