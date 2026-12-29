import CriticalFK.P390Paths

/-! P390: the tree law of S19 as a branching recursion. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P390
open S19 F14

/-- The factor of one address in `treeAtom`. -/
def factor (t : RecursionTree) (a : List ℕ) : ℝ≥0∞ :=
  match nodeAt a t with
  | none => 1
  | some (.node q w _) => wordMass q w

def rawTree (t : RecursionTree) : ℝ≥0∞ := ∏' a, factor t a

theorem treeAtom_eq (p : ℕ) (t : RecursionTree) :
    treeAtom p t = if t.perimeter = p ∧ BalancedTree segmentBudget t then rawTree t else 0 := rfl

theorem tree_induction {C : RecursionTree → Prop}
    (h : ∀ p w ts, (∀ t ∈ ts, C t) → C (.node p w ts)) (t : RecursionTree) : C t := by
  generalize hn : sizeOf t = n
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    rcases t with ⟨p, w, ts⟩
    refine h p w ts fun s hs => ih _ ?_ s rfl
    have := List.sizeOf_lt_of_mem hs
    simp only [RecursionTree.node.sizeOf_spec] at hn
    omega

theorem nodeAt_cons (i : ℕ) (a : List ℕ) (p : ℕ) (w : Word) (ts : List RecursionTree) :
    nodeAt (i :: a) (.node p w ts) = (ts[i]?).bind (nodeAt a) := rfl

/-- The finite set of addresses. -/
theorem exists_addresses (t : RecursionTree) : ∃ s : Finset (List ℕ), ∀ a ∉ s, nodeAt a t = none := by
  induction t using tree_induction with
  | h p w ts ih =>
    choose! s hs using ih
    refine ⟨insert [] ((Finset.univ : Finset (Fin ts.length)).biUnion fun i =>
      (s ts[i]).image (List.cons i.val)), fun a ha => ?_⟩
    rcases a with _ | ⟨i, a⟩
    · simp at ha
    · rw [nodeAt_cons]
      by_cases hi : i < ts.length
      · rw [List.getElem?_eq_getElem hi]
        refine hs _ (List.getElem_mem hi) a fun h => ha ?_
        rw [Finset.mem_insert]
        refine Or.inr (Finset.mem_biUnion.2 ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩)
        exact Finset.mem_image.2 ⟨a, h, rfl⟩
      · rw [List.getElem?_eq_none (by omega)]; rfl

theorem rawTree_node (p : ℕ) (w : Word) (ts : List RecursionTree) :
    rawTree (.node p w ts) = wordMass p w * (ts.map rawTree).prod := by
  choose s hs using exists_addresses
  have one : ∀ t, ∀ a ∉ s t, factor t a = 1 := by
    intro t a ha; simp [factor, hs t a ha]
  have hraw : ∀ t, rawTree t = ∏ a ∈ s t, factor t a := fun t => tprod_eq_prod (one t)
  let S : Finset (List ℕ) := (Finset.univ : Finset (Fin ts.length)).biUnion fun i =>
      (s ts[i]).image (List.cons i.val)
  have hS : ∀ a ∉ insert [] S, factor (.node p w ts) a = 1 := by
    intro a ha
    rcases a with _ | ⟨i, a⟩
    · simp at ha
    · rw [factor, nodeAt_cons]
      by_cases hi : i < ts.length
      · rw [List.getElem?_eq_getElem hi]
        refine one ts[i] a fun h => ha ?_
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨⟨i, hi⟩, Finset.mem_univ _,
          Finset.mem_image.2 ⟨a, h, rfl⟩⟩)
      · rw [List.getElem?_eq_none (by omega)]; rfl
  have hnil : [] ∉ S := by simp [S]
  rw [rawTree, tprod_eq_prod hS, Finset.prod_insert hnil]
  congr 1
  rw [Finset.prod_biUnion]
  · have : (ts.map rawTree).prod = ∏ i : Fin ts.length, rawTree ts[i] := by
      rw [← List.prod_ofFn]
      congr 1
      exact (List.ofFn_getElem_eq_map ts rawTree).symm
    rw [this]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hraw, Finset.prod_image (fun a _ b _ h => (List.cons.inj h).2)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [factor, nodeAt_cons, List.getElem?_eq_getElem i.isLt]; rfl
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha hb
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨_, _, h⟩ := Finset.mem_image.1 hb
    exact hij (Fin.ext (List.cons.inj h).1.symm)

theorem isSegmentFrom_of_mass {p : ℕ} (hp : 0 < p) (t s : ℕ) (w : Word)
    (h : stoppedAtom p t s w ≠ 0) : IsSegmentFrom p t s w := by
  induction t generalizing s w with
  | zero =>
    by_contra hw
    exact h (by simp only [stoppedAtom]; rw [ite_eq_right]; exact hw)
  | succ t ih =>
    by_cases hs : s = 0 ∨ ¬ InBand p s
    · have hw : w = [] := by
        by_contra hw
        exact h (by cases w <;> simp_all [stoppedAtom])
      subst hw
      rcases hs with rfl | hs
      · exact fun hb => by have := hb.1; omega
      · exact hs
    · rcases w with _ | ⟨a, w⟩
      · exact absurd (by rw [stoppedAtom, ite_eq_right hs]) h
      · rw [stoppedAtom, ite_eq_right hs] at h
        push Not at hs
        have h1 := left_ne_zero_of_mul h
        have h2 := right_ne_zero_of_mul h
        refine ⟨hs.2, ?_, ih _ _ h2⟩
        by_contra hv
        exact h1 (ite_eq_right fun h => hv h.2)

theorem isSegment_of_mass {p : ℕ} (hp : 0 < p) {w : Word} (h : wordMass p w ≠ 0) :
    IsSegment p (segmentBudget p) w :=
  ⟨hp, lt_of_lt_of_le Nat.one_pos (le_max_left _ _), isSegmentFrom_of_mass hp _ _ _ h⟩

theorem prod_treeAtom (ts : List RecursionTree) :
    (ts.map fun t => treeAtom t.perimeter t).prod =
      if ∀ t ∈ ts, BalancedTree segmentBudget t then (ts.map rawTree).prod else 0 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.prod_cons, ih, treeAtom_eq]
    by_cases h1 : BalancedTree segmentBudget t <;>
      by_cases h2 : ∀ t ∈ ts, BalancedTree segmentBudget t <;> simp [h1, h2]

/-- Children in their order, with the zero perimeters removed. -/
def liveChildren (p : ℕ) (w : Word) : List ℕ := (children p w).filter (0 < ·)

theorem treeAtom_node {p : ℕ} (hp : 0 < p) (q : ℕ) (w : Word) (ts : List RecursionTree) :
    treeAtom p (.node q w ts) = if q = p then
      wordMass p w * (if ts.map RecursionTree.perimeter = liveChildren p w then
        (ts.map fun t => treeAtom t.perimeter t).prod else 0) else 0 := by
  by_cases hq : q = p
  swap
  · rw [treeAtom_eq, ite_eq_right hq, ite_eq_right fun h => hq h.1]
  subst hq
  rw [ite_eq_left rfl, treeAtom_eq, prod_treeAtom, rawTree_node]
  by_cases hw : wordMass q w = 0
  · simp [hw]
  have hseg := isSegment_of_mass hp hw
  have hiff : BalancedTree segmentBudget (.node q w ts) ↔
      ts.map RecursionTree.perimeter = liveChildren q w ∧
        ∀ t ∈ ts, BalancedTree segmentBudget t := by
    constructor
    · intro h
      cases h with
      | singleton => omega
      | node a b c => exact ⟨b, c⟩
    · exact fun h => .node hseg h.1 h.2
  by_cases h1 : ts.map RecursionTree.perimeter = liveChildren q w <;>
    by_cases h2 : ∀ t ∈ ts, BalancedTree segmentBudget t <;>
      simp [hiff, h1, h2, RecursionTree.perimeter]

theorem lintegral_tree (p : ℕ) (g : RecursionTree → ℝ≥0∞) :
    ∫⁻ t, g t ∂ treeLaw p = ∑' t, treeAtom p t * g t := by
  rw [treeLaw, lintegral_sum_measure]
  exact tsum_congr fun t => by rw [lintegral_smul_measure, lintegral_dirac]; rfl

theorem tsum_tree (g : RecursionTree → ℝ≥0∞) :
    ∑' t, g t = ∑' p, ∑' w, ∑' ts, g (.node p w ts) := by
  let e : ℕ × Word × List RecursionTree ≃ RecursionTree :=
    { toFun := fun x => .node x.1 x.2.1 x.2.2
      invFun := fun t => match t with | .node p w ts => (p, w, ts)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← e.tsum_eq g, ENNReal.tsum_prod']
  exact tsum_congr fun p => ENNReal.tsum_prod'

/-- Independent subtrees: total mass and the mean of an additive function. -/
theorem forest {h : RecursionTree → ℝ≥0∞} (hone : ∀ q, ∑' t, treeAtom q t = 1) (qs : List ℕ) :
    (∑' ts : List RecursionTree, if ts.map RecursionTree.perimeter = qs then
      (ts.map fun t => treeAtom t.perimeter t).prod else 0) = 1 ∧
    (∑' ts : List RecursionTree, (if ts.map RecursionTree.perimeter = qs then
      (ts.map fun t => treeAtom t.perimeter t).prod else 0) * (ts.map h).sum) =
        (qs.map fun q => ∑' t, treeAtom q t * h t).sum := by
  induction qs with
  | nil => constructor <;> rw [tsum_list] <;> simp
  | cons q qs ih =>
    have split : ∀ (t : RecursionTree) (ts : List RecursionTree),
        (if (t :: ts).map RecursionTree.perimeter = q :: qs then
          ((t :: ts).map fun t => treeAtom t.perimeter t).prod else 0) =
        treeAtom q t * (if ts.map RecursionTree.perimeter = qs then
          (ts.map fun t => treeAtom t.perimeter t).prod else 0) := by
      intro t ts
      by_cases h1 : t.perimeter = q
      · subst h1; by_cases h2 : ts.map RecursionTree.perimeter = qs <;> simp [h2]
      · rw [show treeAtom q t = 0 by rw [treeAtom_eq, ite_eq_right fun h => h1 h.1], zero_mul,
          ite_eq_right]
        intro h; exact h1 (List.cons.inj h).1
    constructor
    · rw [tsum_list]
      simp only [split, ENNReal.tsum_mul_left, ih.1, mul_one, hone]
      simp
    · rw [tsum_list]
      simp only [split]
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, mul_zero,
        zero_add, mul_add, ENNReal.tsum_add]
      congr 1
      · refine tsum_congr fun t => ?_
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ih.1, mul_one]
      · simp only [mul_assoc, ENNReal.tsum_mul_left, ih.2]
        rw [ENNReal.tsum_mul_right, hone, one_mul]

/-- One generation of the recursion. -/
theorem tree_step (hone : ∀ q, ∑' t, treeAtom q t = 1) {p : ℕ} (hp : 0 < p)
    (g h : RecursionTree → ℝ≥0∞) (hg : ∀ w ts, g (.node p w ts) = (ts.map h).sum) :
    ∑' t, treeAtom p t * g t = ∑' w, wordMass p w *
      ((liveChildren p w).map fun q => ∑' t, treeAtom q t * h t).sum := by
  rw [tsum_tree, tsum_eq_single p]
  · refine tsum_congr fun w => ?_
    rw [← (forest (h := h) hone (liveChildren p w)).2, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ts => ?_
    rw [treeAtom_node hp, ite_eq_left rfl, hg, mul_assoc]
  · intro q hq
    simp [treeAtom_node hp, hq]

theorem list_sum_count (l : List ℕ) (h : ℕ → ℝ≥0∞) :
    (l.map h).sum = ∑' q, (l.count q : ℝ≥0∞) * h q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have : ∀ q, ((a :: l).count q : ℝ≥0∞) * h q =
        (if q = a then h a else 0) + (l.count q : ℝ≥0∞) * h q := by
      intro q
      by_cases hq : q = a
      · subst hq; simp [add_mul, add_comm]
      · simp [hq, Ne.symm hq]
    simp only [this, ENNReal.tsum_add, tsum_ite_eq]

end CriticalFK.P390
