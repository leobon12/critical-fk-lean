import CriticalFK.I01DefsDisk
import CriticalFK.P384Kernel

/-! The specified fuel bound exhausts every well-formed code. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P504
open I01 F14 S19

theorem point_segment : balancedSegment .point = ⟨[],[.point],0⟩ := by
  simp [balancedSegment,runSegment,segmentBudget,timeUnit,DiskCode.perimeter,InBand]

theorem point_children : recursiveChildren .point = [] := by
  simp [recursiveChildren,point_segment,DiskCode.perimeter]

theorem point_recursion (n : ℕ) : recursionFuel n .point = .node 0 [] [] := by
  cases n <;> simp [recursionFuel,point_segment,point_children,DiskCode.perimeter]

theorem children_wf {d : DiskCode} (hd : d.WellFormed) {e : DiskCode}
    (he : e ∈ recursiveChildren d) : e.WellFormed :=
  run_segment_fillings _ _ d hd e (List.mem_filter.mp he).1

theorem child_nodes {d : DiskCode} (hd : d.WellFormed) {e : DiskCode}
    (he : e ∈ recursiveChildren d) : e.nodes < d.nodes := by
  have hp : 0 < d.perimeter := by
    by_contra hn
    have hz : d.perimeter = 0 := by omega
    have hpt := wellFormed_zero_perimeter d hd hz
    simp [hpt,point_children] at he
  exact segment_child_nodes_lt _ _ d rfl hp (segmentBudget_pos _) e
    (List.mem_filter.mp he).1

theorem recursion_stable (n m : ℕ) (d : DiskCode) (hd : d.WellFormed)
    (hn : d.nodes < n) (hm : d.nodes < m) : recursionFuel n d = recursionFuel m d := by
  induction n generalizing m d with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [recursionFuel]
      congr 1
      apply List.map_congr_left
      intro e he
      have he' := child_nodes hd he
      exact ih m e (children_wf hd he) (by omega) (by omega)

theorem recursion_eq (d : DiskCode) (hd : d.WellFormed) :
    diskRecursion d = .node d.perimeter (balancedSegment d).word
      ((recursiveChildren d).map diskRecursion) := by
  unfold diskRecursion
  rw [recursionFuel]
  congr 1
  apply List.map_congr_left
  intro e he
  exact recursion_stable _ _ e (children_wf hd he) (child_nodes hd he) (by omega)

theorem recursion_perimeter (d : DiskCode) : (diskRecursion d).perimeter = d.perimeter := rfl

theorem live_perimeters (d : DiskCode) (hd : d.WellFormed) :
    (recursiveChildren d).map DiskCode.perimeter =
      (children d.perimeter (balancedSegment d).word).filter (0 < ·) := by
  rw [← run_segment_children d.perimeter (segmentBudget d.perimeter) d hd]
  unfold recursiveChildren balancedSegment
  generalize (runSegment d.perimeter (segmentBudget d.perimeter) d).fillings = ds
  induction ds with
  | nil => rfl
  | cons e ds ih =>
    by_cases he : 0 < e.perimeter <;> simp [he,ih]

theorem recursion_balanced (d : DiskCode) (hd : d.WellFormed) :
    BalancedTree segmentBudget (diskRecursion d) := by
  generalize hn : d.nodes = n
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases hp : 0 < d.perimeter
    · rw [recursion_eq d hd]
      apply BalancedTree.node
      · exact run_segment_valid _ _ d hd rfl hp (segmentBudget_pos _)
      · simpa only [List.map_map,Function.comp_def,recursion_perimeter]
          using live_perimeters d hd
      · intro t ht
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
        exact ih e.nodes (hn ▸ child_nodes hd he) e (children_wf hd he) rfl
    · have he := wellFormed_zero_perimeter d hd (by omega)
      subst d
      rw [diskRecursion,point_recursion]
      exact .singleton

theorem recursion_address (a : List ℕ) (d : DiskCode) (hd : d.WellFormed) :
    nodeAt a (diskRecursion d) = (codeAt a d).map diskRecursion := by
  induction a generalizing d with
  | nil => rfl
  | cons i a ih =>
    rw [recursion_eq d hd]
    simp only [nodeAt,codeAt,List.getElem?_map]
    cases he : (recursiveChildren d)[i]? with
    | none => rfl
    | some e =>
      simp only [Option.map_some,Option.bind_some]
      exact ih e (children_wf hd (List.mem_of_getElem? he))

end CriticalFK.P504
