import CriticalFK.P504Recursion
import CriticalFK.P384Kernel

/-! The word and the recursion tree of a random code have the prescribed laws. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P504
open I01 F14 S19

theorem mass_zero (d : DiskCode) : diskMass 0 d = if d = .point then 1 else 0 := by
  have h0 : ∀ e, e ≠ .point → diskMass 0 e = 0 := by
    intro e he
    by_contra h
    exact he (wellFormed_zero_perimeter e (diskMass_ne_zero h).1 (diskMass_ne_zero h).2)
  split_ifs with h
  · rw [h]
    exact (tsum_eq_single (f := fun e => diskMass 0 e) DiskCode.point h0).symm.trans
      (diskMass_sum 0 (partition_finite 0).ne)
  · exact h0 d h

theorem word_zero (w : Word) : wordMass 0 w = if w = [] then 1 else 0 := by
  have : 0 < segmentBudget 0 := segmentBudget_pos 0
  rw [wordMass]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero this.ne'
  rw [hn]
  simp [stoppedAtom]

theorem word_mass (p : ℕ) (w : Word) :
    ∑' d, diskMass p d * (if (balancedSegment d).word = w then 1 else 0) = wordMass p w := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [word_zero, tsum_eq_single DiskCode.point (fun e he => by rw [mass_zero, ite_eq_right he,
      zero_mul]), mass_zero, ite_eq_left rfl, one_mul, point_segment]
    simp only [eq_comm]
  · rw [P384.word_eq p hp, segmentWordMass]
    refine tsum_congr fun d => ?_
    by_cases hd : diskMass p d = 0
    · simp [hd]
    · rw [balancedSegment, (diskMass_ne_zero hd).2]
      split_ifs <;> simp

theorem tree_zero_atom (t : RecursionTree) :
    treeAtom 0 t = if t = .node 0 [] [] then 1 else 0 := by
  by_cases ht : t = .node 0 [] []
  · subst ht
    rw [P390.treeAtom_eq, ite_eq_left ⟨rfl, .singleton⟩, P390.rawTree_node, ite_eq_left rfl,
      word_zero, ite_eq_left rfl]
    simp
  · rw [ite_eq_right ht, P390.treeAtom_eq, ite_eq_right]
    rintro ⟨h1, h2⟩
    cases h2 with
    | singleton => exact ht rfl
    | node a b c =>
      have := a.1
      simp only [RecursionTree.perimeter] at h1
      omega

/-- Independent codes give independent trees; codes of perimeter zero give none. -/
theorem forest_mass (ts : List RecursionTree) (qs : List ℕ)
    (h : ∀ t ∈ ts, ∀ q, ∑' d, diskMass q d * (if diskRecursion d = t then 1 else 0) =
      treeAtom q t) :
    ∑' ds, tupleWeight diskMass qs ds *
      (if (ds.filter fun e => 0 < e.perimeter).map diskRecursion = ts then 1 else 0) =
      if ts.map RecursionTree.perimeter = qs.filter (0 < ·) then
        (ts.map fun t => treeAtom t.perimeter t).prod else 0 := by
  induction qs generalizing ts with
  | nil =>
    rw [P390.tsum_list]
    cases ts <;> simp [tupleWeight]
  | cons q qs ih =>
    rw [P390.tsum_list]
    simp only [tupleWeight, zero_mul, zero_add]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have h1 : ∀ d, (∑' ds, diskMass 0 d * tupleWeight diskMass qs ds *
          (if ((d :: ds).filter fun e => 0 < e.perimeter).map diskRecursion = ts then 1 else 0)) =
          diskMass 0 d * if ts.map RecursionTree.perimeter = qs.filter (0 < ·) then
            (ts.map fun t => treeAtom t.perimeter t).prod else 0 := by
        intro d
        rw [← ih ts h, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun ds => ?_
        by_cases hd : diskMass 0 d = 0
        · simp [hd]
        · rw [List.filter_cons_of_neg (by simp [(diskMass_ne_zero hd).2]), mul_assoc]
      rw [tsum_congr h1, ENNReal.tsum_mul_right, diskMass_sum 0 (partition_finite 0).ne, one_mul]
      simp
    · have hk : ∀ d ds, diskMass q d * tupleWeight diskMass qs ds *
          (if ((d :: ds).filter fun e => 0 < e.perimeter).map diskRecursion = ts then 1 else 0) =
          diskMass q d * tupleWeight diskMass qs ds *
          (if diskRecursion d :: (ds.filter fun e => 0 < e.perimeter).map diskRecursion = ts
            then 1 else 0) := by
        intro d ds
        by_cases hd : diskMass q d = 0
        · simp [hd]
        · rw [List.filter_cons_of_pos (by simp [(diskMass_ne_zero hd).2, hq]), List.map_cons]
      simp only [hk]
      cases ts with
      | nil => simp [hq]
      | cons t ts =>
        have h1 : ∀ d, (∑' ds, diskMass q d * tupleWeight diskMass qs ds *
            (if diskRecursion d :: (ds.filter fun e => 0 < e.perimeter).map diskRecursion =
              t :: ts then 1 else 0)) =
            (diskMass q d * if diskRecursion d = t then 1 else 0) *
              if ts.map RecursionTree.perimeter = qs.filter (0 < ·) then
                (ts.map fun t => treeAtom t.perimeter t).prod else 0 := by
          intro d
          rw [← ih ts (fun t ht => h t (List.mem_cons_of_mem _ ht)), ← ENNReal.tsum_mul_left]
          refine tsum_congr fun ds => ?_
          by_cases h1 : diskRecursion d = t <;>
            by_cases h2 : (ds.filter fun e => 0 < e.perimeter).map diskRecursion = ts <;>
            simp [h1, h2]
        rw [tsum_congr h1, ENNReal.tsum_mul_right, h t List.mem_cons_self]
        by_cases h2 : t.perimeter = q
        · subst h2
          by_cases h3 : ts.map RecursionTree.perimeter = qs.filter (0 < ·) <;> simp [hq, h3]
        · rw [P384.treeAtom_perimeter h2, zero_mul, ite_eq_right]
          intro h3
          rw [List.filter_cons_of_pos (by simpa using hq)] at h3
          exact h2 (List.cons.inj h3).1

/-- Any event of the word and the fillings of the first segment. -/
theorem segment_event {p : ℕ} (hp : 0 < p) (w : Word) (G : List DiskCode → ℝ≥0∞) :
    ∑' d, diskMass p d * (if (balancedSegment d).word = w then G (balancedSegment d).fillings
      else 0) = wordMass p w * ∑' ds, tupleWeight diskMass (children p w) ds * G ds := by
  have h1 := segmentJoint_expectation p fun w' ds => if w' = w then G ds else 0
  rw [tsum_eq_single w (fun w' h => by simp [h])] at h1
  simp only [ite_true, stopped_word_fillings p hp w, fillingProduct_tuple, mul_assoc,
    ENNReal.tsum_mul_left] at h1
  rw [P384.word_eq p hp, h1]
  refine tsum_congr fun d => ?_
  by_cases hd : diskMass p d = 0
  · simp [hd]
  · rw [balancedSegment, (diskMass_ne_zero hd).2]

theorem tree_mass (t : RecursionTree) : ∀ p,
    ∑' d, diskMass p d * (if diskRecursion d = t then 1 else 0) = treeAtom p t := by
  induction t using P390.tree_induction with
  | h q w ts ih =>
    intro p
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [tree_zero_atom, tsum_eq_single DiskCode.point (fun e he => by rw [mass_zero,
        ite_eq_right he, zero_mul]), mass_zero, ite_eq_left rfl, one_mul, diskRecursion,
        point_recursion]
      simp only [eq_comm]
    · rw [P390.treeAtom_node hp]
      by_cases hq : q = p
      · subst hq
        rw [ite_eq_left rfl]
        change _ = wordMass q w * (if ts.map RecursionTree.perimeter =
          (children q w).filter (0 < ·) then _ else 0)
        rw [← forest_mass ts (children q w) ih, ← segment_event hp]
        refine tsum_congr fun d => ?_
        by_cases hd : diskMass q d = 0
        · simp [hd]
        · obtain ⟨hw, hper⟩ := diskMass_ne_zero hd
          congr 1
          rw [recursion_eq d hw, hper, recursiveChildren]
          simp only [RecursionTree.node.injEq, true_and]
          by_cases h1 : (balancedSegment d).word = w <;> simp [h1]
      · rw [ite_eq_right hq]
        refine ENNReal.tsum_eq_zero.2 fun d => ?_
        by_cases hd : diskMass p d = 0
        · simp [hd]
        · rw [ite_eq_right, mul_zero]
          intro h
          have h1 := congrArg RecursionTree.perimeter h
          rw [recursion_perimeter, (diskMass_ne_zero hd).2] at h1
          exact hq h1.symm

end CriticalFK.P504
