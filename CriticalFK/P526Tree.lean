import CriticalFK.P391Counts
import CriticalFK.P391Volume
import CriticalFK.P384Tree

/-! P526: first moment of the marked nodes of the recursion tree. A mark which is read from the
word of the node has conditional mean at most ε, so the mean number of marked nodes on a
stopping line is at most ε times the mean number of nodes. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P526
open F14 S19

/-- Sum over the nodes of generation `n` of a function of the ancestry line times a mark. -/
def nodeSum (X : RecursionTree → ℝ≥0∞) : ℕ → (List ℕ → ℝ≥0∞) → RecursionTree → ℝ≥0∞
  | 0, F, t => F [t.perimeter] * X t
  | n + 1, F, .node p _ ts => (ts.map (nodeSum X n fun l => F (p :: l))).sum

theorem tree_one (q : ℕ) : ∑' t, treeAtom q t = 1 := P384.tree_one P384.word_eq q

theorem nodeSum_mean {X : RecursionTree → ℝ≥0∞} {W : ℕ → ℝ≥0∞} {ε : ℝ≥0∞}
    (h : ∀ q, 0 < q → ∑' t, treeAtom q t * X t ≤ ε * W q) (n : ℕ) (F : List ℕ → ℝ≥0∞) (p : ℕ) (hp : 0 < p) :
    ∑' t, treeAtom p t * nodeSum X n F t ≤ ε * ∑' t, treeAtom p t * P390.treeSum W n F t := by
  induction n generalizing F p with
  | zero =>
    have e1 : ∀ t, treeAtom p t * nodeSum X 0 F t = F [p] * (treeAtom p t * X t) := by
      intro t
      by_cases ht : t.perimeter = p
      · rw [nodeSum, ht]; ring
      · rw [P384.treeAtom_perimeter ht]; simp
    have e2 : ∀ t, treeAtom p t * P390.treeSum W 0 F t = treeAtom p t * (F [p] * W p) := by
      intro t
      by_cases ht : t.perimeter = p
      · rw [P390.treeSum, ht]
      · rw [P384.treeAtom_perimeter ht]; simp
    simp only [e1, e2]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tree_one, one_mul]
    calc _ ≤ F [p] * (ε * W p) := by gcongr; exact h p hp
      _ = _ := by ring
  | succ n ih =>
    rw [P390.tree_step tree_one hp _ (nodeSum X n fun l => F (p :: l)) fun w ts => rfl,
      P390.tree_step tree_one hp _ (P390.treeSum W n fun l => F (p :: l)) fun w ts => rfl,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun q hq => ih _ q ?_
    simpa using (List.mem_filter.1 hq).2

theorem nodeSum_eq (X : RecursionTree → ℝ≥0∞) (n : ℕ) (F : List ℕ → ℝ≥0∞) (t : RecursionTree) :
    nodeSum X n F t = ∑' a : List ℕ, if a.length = n then
      (nodeAt a t).elim 0 fun s => F (P390.perims t a) * X s else 0 := by
  induction n generalizing F t with
  | zero =>
    rw [P390.tsum_list]
    simp [nodeSum, P390.perims, P390.nodePerimeter_nil, nodeAt]
  | succ n ih =>
    rcases t with ⟨p, w, ts⟩
    rw [P390.tsum_list, nodeSum, P390.list_sum_index]
    rw [ite_eq_right (by simp), zero_add]
    refine tsum_congr fun i => ?_
    rcases h : ts[i]? with _ | s
    · simp [P390.nodeAt_cons, h]
    · rw [Option.elim_some, ih]
      refine tsum_congr fun a => ?_
      rw [P390.perims_cons h, P390.nodeAt_cons, h]
      simp

/-- Mean of a mark which is read from the first word. -/
theorem mark_mean {q : ℕ} (hq : 0 < q) (X : RecursionTree → ℝ≥0∞) (Y : Word → ℝ≥0∞)
    (h : ∀ w ts, X (.node q w ts) = Y w) : ∑' t, treeAtom q t * X t = ∑' w, wordMass q w * Y w := by
  rw [P384.tsum_node]
  refine tsum_congr fun w => ?_
  simp only [h, P390.treeAtom_node hq, ite_true]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
    (P390.forest (h := fun _ => 0) tree_one (P390.liveChildren q w)).1, mul_one]

/-- The node has a word shorter than `ρ` times its budget and perimeter above `m`. -/
def ShortNode (ρ m : ℝ) : RecursionTree → Prop
  | .node q w _ => m < q ∧ (w.length : ℝ) < ρ * segmentBudget q

/-- Before the first crossing, the nodes above `P e^{-(K+1)}` are in the first `K+1` bands. -/
theorem line_bands {P : ℝ} (hP : 0 < P) (K : ℕ) (t : RecursionTree) :
    weightedLine (fun q => if P * Real.exp (-(K+1:ℝ)) < q then 1 else 0) t (BeforeCrossing P t) ≤
      ∑ k ∈ Finset.range (K+1), bandCount P k t := by
  have hs : ∑ k ∈ Finset.range (K+1), bandCount P k t = ∑' a : List ℕ, ∑ k ∈ Finset.range (K+1),
      (if BeforeCrossing P t a ∧ InPerimeterBand P k (nodePerimeter t a) then 1 else 0) :=
    (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
  rw [hs, weightedLine]
  refine ENNReal.tsum_le_tsum fun a => ?_
  split_ifs with h1 h2
  · set q := nodePerimeter t a
    have hq0 : (0:ℝ) < q := (by positivity : (0:ℝ) < P * Real.exp (-(K+1:ℝ))).trans h2
    have hqP : (q:ℝ) ≤ P := by simpa [q] using h1.2 a.length le_rfl
    set x := Real.log (P / q)
    have hx0 : 0 ≤ x := Real.log_nonneg ((one_le_div hq0).mpr hqP)
    have hqx : (q:ℝ) = P * Real.exp (-x) := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    have hxK : x < K + 1 := by
      rw [hqx] at h2
      have := Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left h2 hP.le)
      linarith
    have hk : ⌊x⌋₊ ∈ Finset.range (K+1) := by
      rw [Finset.mem_range, Nat.floor_lt hx0]; push_cast; exact hxK
    refine le_trans ?_ (Finset.single_le_sum (f := fun k =>
      (if BeforeCrossing P t a ∧ InPerimeterBand P k (nodePerimeter t a) then (1:ℝ≥0∞) else 0)) (fun _ _ => zero_le) hk)
    rw [ite_eq_left]
    refine ⟨h1, by exact_mod_cast hq0, ?_, ?_⟩
    · change P * Real.exp (-((⌊x⌋₊:ℝ)+1)) < (q:ℝ)
      rw [hqx]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith [Nat.lt_floor_add_one x])) hP
    · change (q:ℝ) ≤ P * Real.exp (-(⌊x⌋₊:ℝ))
      rw [hqx]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Nat.floor_le hx0])) hP.le
  · exact zero_le
  · exact zero_le

/-- First moment of the short nodes before the first crossing. -/
theorem short_nodes {ρ ε P : ℝ} (hP : 0 < P) (K : ℕ)
    (h : ∀ q : ℕ, P * Real.exp (-(K+1:ℝ)) < q →
      (∑' w : Word, if (w.length : ℝ) < ρ * segmentBudget q then wordMass q w else 0) ≤ ENNReal.ofReal ε)
    (p : ℕ) (hp : 0 < p) :
    treeLaw p {t | ∃ a s, nodeAt a t = some s ∧ BeforeCrossing P t a ∧ ShortNode ρ (P * Real.exp (-(K+1:ℝ))) s} ≤
      ENNReal.ofReal ε * ∑ k ∈ Finset.range (K+1), ∫⁻ t, bandCount P k t ∂ treeLaw p := by
  set m := P * Real.exp (-(K+1:ℝ))
  have hm : 0 < m := by positivity
  let X : RecursionTree → ℝ≥0∞ := fun s => if ShortNode ρ m s then 1 else 0
  let W : ℕ → ℝ≥0∞ := fun q => if m < q then 1 else 0
  let F : List ℕ → ℝ≥0∞ := fun l => if ∀ x ∈ l, (x:ℝ) ≤ P then 1 else 0
  have hX : ∀ q, 0 < q → ∑' t, treeAtom q t * X t ≤ ENNReal.ofReal ε * W q := by
    intro q hq
    by_cases hmq : m < q
    · rw [mark_mean hq X (fun w => if (w.length : ℝ) < ρ * segmentBudget q then 1 else 0)
        (fun w ts => by simp only [X, ShortNode, hmq, true_and])]
      simp only [W, hmq, ite_true, mul_one, mul_ite, mul_zero]
      exact h q hmq
    · rw [mark_mean hq X (fun _ => 0) (fun w ts => by simp only [X, ShortNode, hmq, false_and, ite_false])]
      simp
  have hbefore : ∀ t a, BeforeCrossing P t a ↔ nodeAt a t ≠ none ∧ ∀ x ∈ P390.perims t a, (x:ℝ) ≤ P :=
    fun t a => P390.before_iff P t a
  have key : ∀ t, ({t | ∃ a s, nodeAt a t = some s ∧ BeforeCrossing P t a ∧ ShortNode ρ m s} :
      Set RecursionTree).indicator 1 t ≤ ∑' n, nodeSum X n F t := by
    intro t
    by_cases ht : t ∈ {t | ∃ a s, nodeAt a t = some s ∧ BeforeCrossing P t a ∧ ShortNode ρ m s}
    swap
    · rw [indicator_of_notMem ht]; exact zero_le
    rw [indicator_of_mem ht]
    obtain ⟨a, s, hs, hb, hsh⟩ := ht
    refine le_trans ?_ (ENNReal.le_tsum (f := fun n => nodeSum X n F t) a.length)
    rw [nodeSum_eq]
    refine le_trans ?_ (ENNReal.le_tsum a)
    have hF : F (P390.perims t a) = 1 := ite_eq_left ((hbefore t a).mp hb).2
    have hXs : X s = 1 := ite_eq_left hsh
    rw [ite_eq_left rfl, hs, Option.elim_some, hF, hXs, mul_one]
    exact le_rfl
  calc treeLaw p _ = ∫⁻ t, ({t | ∃ a s, nodeAt a t = some s ∧ BeforeCrossing P t a ∧ ShortNode ρ m s} :
        Set RecursionTree).indicator 1 t ∂ treeLaw p := (lintegral_indicator_one (MeasurableSet.of_discrete)).symm
    _ ≤ ∫⁻ t, ∑' n, nodeSum X n F t ∂ treeLaw p := lintegral_mono key
    _ = ∑' n, ∑' t, treeAtom p t * nodeSum X n F t := by
      rw [P390.lintegral_tree]; simp only [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
    _ ≤ ∑' n, ENNReal.ofReal ε * ∑' t, treeAtom p t * P390.treeSum W n F t :=
      ENNReal.tsum_le_tsum fun n => nodeSum_mean hX n F p hp
    _ = ENNReal.ofReal ε * ∫⁻ t, weightedLine W t (BeforeCrossing P t) ∂ treeLaw p := by
      rw [ENNReal.tsum_mul_left, P390.lintegral_tree]
      congr 1
      simp only [fun t => P390.weightedLine_eq W t (BeforeCrossing P t) (fun l => ∀ x ∈ l, (x:ℝ) ≤ P) (hbefore t),
        ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun t => tsum_congr fun n => ?_
      congr 2
      funext l
      simp only [F]
      split_ifs <;> rfl
    _ ≤ ENNReal.ofReal ε * ∫⁻ t, ∑ k ∈ Finset.range (K+1), bandCount P k t ∂ treeLaw p := by
      gcongr with t; exact line_bands hP K t
    _ = _ := by rw [lintegral_finsetSum _ fun k _ => measurable_from_top]

end CriticalFK.P526
