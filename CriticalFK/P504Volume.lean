import CriticalFK.P504Recursion
import CriticalFK.P390Tree
import CriticalFK.F14Rebuild

/-! The volume of a disk is the volume exposed by all segments of its recursion. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P504
open I01 F14 S19

theorem tsum_entries {α : Type} (ts : List α) (F : Option α → ℝ≥0∞) (h0 : F none = 0) :
    ∑' i : ℕ, F ts[i]? = (ts.map fun t => F (some t)).sum := by
  induction ts with
  | nil => simp [h0]
  | cons t ts ih =>
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, ih, List.map_cons, List.sum_cons]

theorem exposed_node (p : ℕ) (w : Word) (ts : List RecursionTree) :
    treeExposed (.node p w ts) = exposedVolume w + (ts.map treeExposed).sum := by
  rw [treeExposed, P390.tsum_list]
  congr 1
  exact tsum_entries ts (fun o => ∑' l, match o.bind (nodeAt l) with
    | none => 0
    | some (.node _ w _) => (exposedVolume w : ℝ≥0∞)) (by simp)

theorem live_volume (ds : List DiskCode) (h : ∀ d ∈ ds, d.WellFormed) :
    ((ds.filter fun e => 0 < e.perimeter).map DiskCode.volume).sum =
      (ds.map DiskCode.volume).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have ih := ih fun e he => h e (List.mem_cons_of_mem _ he)
    by_cases hd : 0 < d.perimeter
    · simp [hd, ih]
    · have : d = .point := wellFormed_zero_perimeter d (h d List.mem_cons_self) (by omega)
      subst this
      simpa [DiskCode.perimeter, DiskCode.volume] using ih

theorem word_volume (d : DiskCode) : exposedVolume (balancedSegment d).word +
    ((balancedSegment d).fillings.map DiskCode.volume).sum = d.volume := by
  rw [← segment_volume d.perimeter (segmentBudget d.perimeter) d, segment_exposure, add_comm]
  rfl

theorem recursion_volume (d : DiskCode) (hd : d.WellFormed) :
    treeExposed (diskRecursion d) = d.volume := by
  generalize hn : d.nodes = n
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    rw [recursion_eq d hd, exposed_node, List.map_map]
    have h1 : (recursiveChildren d).map (treeExposed ∘ diskRecursion) =
        (recursiveChildren d).map fun e => (e.volume : ℝ≥0∞) :=
      List.map_congr_left fun e he =>
        ih _ (hn ▸ child_nodes hd he) e (children_wf hd he) rfl
    have h2 : ∀ l : List DiskCode, (l.map fun e => (e.volume : ℝ≥0∞)).sum =
        ((l.map DiskCode.volume).sum : ℕ) := by
      intro l
      induction l with
      | nil => simp
      | cons e l ih => simp [ih]
    rw [h1, h2, recursiveChildren, live_volume _ (run_segment_fillings _ _ d hd), ← Nat.cast_add,
      word_volume]

end CriticalFK.P504
