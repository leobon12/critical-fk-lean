import CriticalFK.P390Tree
import CriticalFK.F14TotalNormalization

/-! P384: the balanced recursion ends almost surely, so the tree law has mass one.
Upper bound: induction on the size of the tree. Lower bound: the codes with at
most n nodes have a tree, since every child has fewer nodes. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P384
open F14 S19

theorem treeAtom_perimeter {q : ℕ} {t : RecursionTree} (h : t.perimeter ≠ q) :
    treeAtom q t = 0 := by
  rw [P390.treeAtom_eq, ite_eq_right fun hh => h hh.1]

/-- Independent branches with an arbitrary extra weight. -/
theorem forest_weight (h : RecursionTree → ℝ≥0∞) (qs : List ℕ) (ts : List RecursionTree) :
    (if ts.map RecursionTree.perimeter = qs then
      (ts.map fun t => treeAtom t.perimeter t * h t).prod else 0) =
      tupleWeight (fun q t => treeAtom q t * h t) qs ts := by
  induction qs generalizing ts with
  | nil => cases ts <;> simp [tupleWeight]
  | cons q qs ih =>
    cases ts with
    | nil => simp [tupleWeight]
    | cons t ts =>
      rw [tupleWeight, ← ih]
      by_cases h1 : t.perimeter = q
      · subst h1; by_cases h2 : ts.map RecursionTree.perimeter = qs <;> simp [h2]
      · rw [treeAtom_perimeter h1, zero_mul, zero_mul, ite_eq_right]
        intro h2; exact h1 (List.cons.inj h2).1

theorem forest_sum (h : RecursionTree → ℝ≥0∞) (qs : List ℕ) :
    (∑' ts : List RecursionTree, if ts.map RecursionTree.perimeter = qs then
      (ts.map fun t => treeAtom t.perimeter t * h t).prod else 0) =
      (qs.map fun q => ∑' t, treeAtom q t * h t).prod := by
  simp only [forest_weight]
  exact tsum_tupleWeight _ _

/-- One generation of the tree sum, with an extra weight of the branches. -/
theorem tree_sum {p : ℕ} (hp : 0 < p) (h : List RecursionTree → ℝ≥0∞) :
    ∑' w, ∑' ts, treeAtom p (.node p w ts) * h ts =
      ∑' w, wordMass p w * ∑' ts, (if ts.map RecursionTree.perimeter = P390.liveChildren p w then
        (ts.map fun t => treeAtom t.perimeter t).prod else 0) * h ts := by
  refine tsum_congr fun w => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun ts => by
    rw [P390.treeAtom_node hp, ite_eq_left rfl, mul_assoc]

theorem tsum_node (p : ℕ) (g : RecursionTree → ℝ≥0∞) :
    ∑' t, treeAtom p t * g t =
      ∑' w, ∑' ts, treeAtom p (.node p w ts) * g (.node p w ts) := by
  rw [P390.tsum_tree, tsum_eq_single p]
  intro q hq
  refine ENNReal.tsum_eq_zero.2 fun w => ENNReal.tsum_eq_zero.2 fun ts => ?_
  rw [treeAtom_perimeter (t := .node q w ts) hq, zero_mul]

theorem tree_zero : ∑' t, treeAtom 0 t = 1 := by
  have hb : ∀ t, treeAtom 0 t = if t = .node 0 [] [] then 1 else 0 := by
    intro t
    by_cases ht : t = .node 0 [] []
    · subst ht
      rw [P390.treeAtom_eq, ite_eq_left ⟨rfl, .singleton⟩, P390.rawTree_node, ite_eq_left rfl]
      simp [wordMass, segmentBudget, timeUnit, stoppedAtom]
    · rw [ite_eq_right ht, P390.treeAtom_eq, ite_eq_right]
      rintro ⟨h1, h2⟩
      cases h2 with
      | singleton => exact ht rfl
      | node a b c =>
        have := a.1
        simp only [RecursionTree.perimeter] at h1
        omega
  simp only [hb]
  exact tsum_ite_eq _ _

theorem live_prod {M : ℕ → ℝ≥0∞} (hM : M 0 = 1) (qs : List ℕ) :
    ((qs.filter (0 < ·)).map M).prod = (qs.map M).prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    by_cases hq : 0 < q
    · simp [hq, ih]
    · obtain rfl : q = 0 := by omega
      simp [hM, ih]

theorem prod_mono {f g : ℕ → ℝ≥0∞} (h : ∀ q, f q ≤ g q) (qs : List ℕ) :
    (qs.map f).prod ≤ (qs.map g).prod := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih => simpa using mul_le_mul' (h q) ih

variable (hword : ∀ p > 0, ∀ w, wordMass p w = segmentWordMass p w)
include hword

theorem word_sum {p : ℕ} (hp : 0 < p) : ∑' w, wordMass p w = 1 := by
  simp only [hword p hp]
  have h := word_expectation p (fun _ => 1)
  simp only [mul_one] at h
  rw [h, diskMass_sum p (partition_finite p).ne]

/-- Trees of bounded size have total mass at most one. -/
theorem tree_le_size (n : ℕ) : ∀ p, ∑' t, treeAtom p t * (if sizeOf t < n then 1 else 0) ≤ 1 := by
  induction n with
  | zero => intro p; simp
  | succ n ih =>
    intro p
    by_cases hp : p = 0
    · subst hp
      calc _ ≤ ∑' t, treeAtom 0 t := ENNReal.tsum_le_tsum fun t => by split_ifs <;> simp
        _ = 1 := tree_zero
        _ ≤ 1 := le_rfl
    have hp : 0 < p := Nat.pos_of_ne_zero hp
    rw [tsum_node]
    have hle : ∀ w ts, treeAtom p (.node p w ts) * (if sizeOf (RecursionTree.node p w ts) < n + 1
        then (1 : ℝ≥0∞) else 0) ≤ treeAtom p (.node p w ts) *
          (ts.map fun t => if sizeOf t < n then (1 : ℝ≥0∞) else 0).prod := by
      intro w ts
      refine mul_le_mul' le_rfl ?_
      split_ifs with hs
      · rw [List.prod_eq_one]
        intro y hy
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
        have := List.sizeOf_lt_of_mem ht
        simp only [RecursionTree.node.sizeOf_spec] at hs
        rw [ite_eq_left (by omega)]
      · exact zero_le
    refine (ENNReal.tsum_le_tsum fun w => ENNReal.tsum_le_tsum fun ts => hle w ts).trans ?_
    rw [tree_sum hp]
    refine le_trans (ENNReal.tsum_le_tsum fun w => mul_le_of_le_one_right zero_le ?_)
      (word_sum hword hp).le
    have he : ∀ ts : List RecursionTree,
        (if ts.map RecursionTree.perimeter = P390.liveChildren p w then
          (ts.map fun t => treeAtom t.perimeter t).prod else 0) *
          (ts.map fun t => if sizeOf t < n then (1 : ℝ≥0∞) else 0).prod =
        (if ts.map RecursionTree.perimeter = P390.liveChildren p w then
          (ts.map fun t => treeAtom t.perimeter t *
            (if sizeOf t < n then (1 : ℝ≥0∞) else 0)).prod else 0) := by
      intro ts
      split_ifs
      · rw [List.prod_map_mul]
      · rw [zero_mul]
    refine (le_of_eq (tsum_congr he)).trans ?_
    rw [forest_sum (fun t => if sizeOf t < n then (1 : ℝ≥0∞) else 0)]
    refine (prod_mono ih _).trans ?_
    simp

theorem tree_le_one (p : ℕ) : ∑' t, treeAtom p t ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_trans ?_ (tree_le_size hword ((s.sup fun t => sizeOf t) + 1) p)
  refine le_trans (Finset.sum_le_sum fun t ht => ?_) (ENNReal.sum_le_tsum s)
  rw [ite_eq_left (Nat.lt_succ_of_le (Finset.le_sup (f := fun t => sizeOf t) ht)), mul_one]

/-- Codes with few nodes are covered by finite trees. -/
theorem tree_ge_nodes (n : ℕ) :
    ∀ p, ∑' d, diskMass p d * (if d.nodes < n then 1 else 0) ≤ ∑' t, treeAtom p t := by
  induction n with
  | zero => intro p; simp
  | succ n ih =>
    intro p
    by_cases hp : p = 0
    · subst hp
      rw [tree_zero]
      exact (ENNReal.tsum_le_tsum fun d => by split_ifs <;> simp).trans
        (diskMass_sum 0 (partition_finite 0).ne).le
    have hp : 0 < p := Nat.pos_of_ne_zero hp
    let ind : DiskCode → ℝ≥0∞ := fun d => if d.nodes < n then 1 else 0
    calc ∑' d, diskMass p d * (if d.nodes < n + 1 then 1 else 0)
        ≤ ∑' d, diskMass p d *
            ((runSegment p (segmentBudget p) d).fillings.map ind).prod := by
          refine ENNReal.tsum_le_tsum fun d => ?_
          by_cases hd : diskMass p d = 0
          · simp [hd]
          refine mul_le_mul' le_rfl ?_
          split_ifs with hs
          · rw [List.prod_eq_one]
            intro y hy
            obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
            have := segment_child_nodes_lt p _ d (diskMass_ne_zero hd).2 hp
              (segmentBudget_pos p) e he
            exact ite_eq_left (by omega)
          · exact zero_le
      _ = ∑' w, ∑' ds, segmentJointMass p w ds * (ds.map ind).prod :=
          (segmentJoint_expectation p fun _ ds => (ds.map ind).prod).symm
      _ = ∑' w, wordMass p w * ((children p w).map fun q => ∑' d, diskMass q d * ind d).prod := by
          refine tsum_congr fun w => ?_
          simp_rw [stopped_word_fillings p hp w, fillingProduct_tuple, mul_assoc,
            ENNReal.tsum_mul_left, hword p hp]
          congr 1
          rw [← tsum_tupleWeight]
          refine tsum_congr fun ds => ?_
          generalize children p w = qs
          induction qs generalizing ds with
          | nil => cases ds <;> simp [tupleWeight]
          | cons q qs ihq =>
            cases ds with
            | nil => simp [tupleWeight]
            | cons d ds => simp only [tupleWeight, List.map_cons, List.prod_cons, ← ihq]; ring
      _ ≤ ∑' w, wordMass p w * ((children p w).map fun q => ∑' t, treeAtom q t).prod :=
          ENNReal.tsum_le_tsum fun w => mul_le_mul' le_rfl (prod_mono ih _)
      _ = ∑' t, treeAtom p t := by
          have h1 := tsum_node p (fun _ => 1)
          have h2 := tree_sum hp (fun _ => 1)
          simp only [mul_one] at h1 h2
          rw [h1, h2]
          refine tsum_congr fun w => ?_
          have h3 := forest_sum (fun _ => 1) (P390.liveChildren p w)
          simp only [mul_one] at h3
          rw [h3, P390.liveChildren, live_prod tree_zero]

theorem tree_one (p : ℕ) : ∑' t, treeAtom p t = 1 := by
  refine le_antisymm (tree_le_one hword p) ?_
  rw [← diskMass_sum p (partition_finite p).ne, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_trans ?_ (tree_ge_nodes hword ((s.sup fun d => d.nodes) + 1) p)
  refine le_trans (Finset.sum_le_sum fun d hd => ?_) (ENNReal.sum_le_tsum s)
  rw [ite_eq_left (Nat.lt_succ_of_le (Finset.le_sup (f := fun d => d.nodes) hd)), mul_one]

theorem treeLaw_prob (p : ℕ) : IsProbabilityMeasure (treeLaw p) := by
  constructor
  have h := P390.lintegral_tree p (fun _ => 1)
  simpa [tree_one hword p] using h

end CriticalFK.P384
