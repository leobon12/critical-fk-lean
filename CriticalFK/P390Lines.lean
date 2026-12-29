import CriticalFK.P390Tree
import CriticalFK.P390Upper

/-! P390: the general many-to-one formula for the tree law, and stopping lines
of the tree as sums over generations. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P390
open S19 F14

/-- Sum over the nodes of generation `n` of a function of the perimeters on
the ancestry line times a weight of the last one. -/
def treeSum (W : ℕ → ℝ≥0∞) : ℕ → (List ℕ → ℝ≥0∞) → RecursionTree → ℝ≥0∞
  | 0, F, t => F [t.perimeter] * W t.perimeter
  | n + 1, F, .node p _ ts => (ts.map (treeSum W n fun l => F (p :: l))).sum

theorem K_zero (p : ℕ) : K p 0 = 0 := by simp [K]

/-- **Many to one.** -/
theorem many_to_one (hone : ∀ q, ∑' t, treeAtom q t = 1)
    (hV : ∀ p > 0, 0 < meanVolume p ∧ meanVolume p < ∞) (n : ℕ) (F : List ℕ → ℝ≥0∞)
    (p : ℕ) (hp : 0 < p) :
    ∑' t, treeAtom p t * treeSum meanVolume n F t = meanVolume p * pathSum K n F p := by
  induction n generalizing F p with
  | zero =>
    have : ∀ t, treeAtom p t * treeSum meanVolume 0 F t =
        treeAtom p t * (F [p] * meanVolume p) := by
      intro t
      by_cases h : t.perimeter = p
      · rw [treeSum, h]
      · rw [show treeAtom p t = 0 by rw [treeAtom_eq, ite_eq_right fun h' => h h'.1],
          zero_mul, zero_mul]
    simp only [this]
    rw [ENNReal.tsum_mul_right, hone, one_mul, pathSum, mul_comm]
  | succ n ih =>
    rw [tree_step hone hp _ (treeSum meanVolume n fun l => F (p :: l)) fun w ts => rfl]
    set S : ℕ → ℝ≥0∞ := fun q => pathSum K n (fun l => F (p :: l)) q
    have h1 : ∀ w, ((liveChildren p w).map fun q =>
        ∑' t, treeAtom q t * treeSum meanVolume n (fun l => F (p :: l)) t).sum =
        ∑' q, ((liveChildren p w).count q : ℝ≥0∞) * (meanVolume q * S q) := by
      intro w
      rw [← list_sum_count]
      congr 1
      refine List.map_congr_left fun q hq => ih _ q ?_
      simpa using (List.mem_filter.1 hq).2
    simp only [h1, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm, pathSum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun q => ?_
    by_cases hq : q = 0
    · subst hq
      have : ∀ w, (liveChildren p w).count 0 = 0 := fun w =>
        List.count_eq_zero.2 fun h => by simpa using (List.mem_filter.1 h).2
      simp [this, K_zero]
    · have hq' : 0 < q := Nat.pos_of_ne_zero hq
      have hc : ∀ w, (liveChildren p w).count q = (children p w).count q := fun w =>
        List.count_filter (by simpa using hq')
      simp only [hc, ← mul_assoc]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
      change meanChildren p q * _ * _ = _
      rw [K, ite_eq_left ⟨hp, hq'⟩, ← mul_assoc,
        ENNReal.mul_div_cancel (hV p hp).1.ne' (hV p hp).2.ne, mul_comm (meanChildren p q)]

/-- Perimeters on the ancestry line of an address. -/
def perims (t : RecursionTree) (a : List ℕ) : List ℕ :=
  (List.range (a.length + 1)).map fun i => nodePerimeter t (a.take i)

theorem nodePerimeter_nil (t : RecursionTree) : nodePerimeter t [] = t.perimeter := rfl

theorem nodePerimeter_cons {ts : List RecursionTree} {i : ℕ} {s : RecursionTree}
    (h : ts[i]? = some s) (p : ℕ) (w : Word) (a : List ℕ) :
    nodePerimeter (.node p w ts) (i :: a) = nodePerimeter s a := by
  rw [nodePerimeter, nodeAt_cons, h]; rfl

theorem perims_cons {ts : List RecursionTree} {i : ℕ} {s : RecursionTree}
    (h : ts[i]? = some s) (p : ℕ) (w : Word) (a : List ℕ) :
    perims (.node p w ts) (i :: a) = p :: perims s a := by
  rw [perims, List.range_succ_eq_map, List.map_cons, List.map_map, perims]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  exact nodePerimeter_cons h p w _

theorem list_sum_index (l : List RecursionTree) (h : RecursionTree → ℝ≥0∞) :
    (l.map h).sum = ∑' i : ℕ, (l[i]?).elim 0 h := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [tsum_eq_zero_add' ENNReal.summable, List.map_cons, List.sum_cons, ih]
    simp

theorem treeSum_eq (W : ℕ → ℝ≥0∞) (n : ℕ) (F : List ℕ → ℝ≥0∞) (t : RecursionTree) :
    treeSum W n F t = ∑' a : List ℕ, if a.length = n ∧ nodeAt a t ≠ none then
      F (perims t a) * W (nodePerimeter t a) else 0 := by
  induction n generalizing F t with
  | zero =>
    rw [tsum_list]
    simp [treeSum, perims, nodePerimeter_nil, nodeAt]
  | succ n ih =>
    rcases t with ⟨p, w, ts⟩
    rw [tsum_list, treeSum, list_sum_index]
    rw [ite_eq_right (by simp), zero_add]
    refine tsum_congr fun i => ?_
    rcases h : ts[i]? with _ | s
    · simp [nodeAt_cons, h]
    · rw [Option.elim_some, ih]
      refine tsum_congr fun a => ?_
      rw [perims_cons h, nodePerimeter_cons h, nodeAt_cons, h]
      simp

/-- A stopping line which is read from the ancestry line. -/
theorem weightedLine_eq (W : ℕ → ℝ≥0∞) (t : RecursionTree) (A A' : List ℕ → Prop)
    (h : ∀ a, A a ↔ nodeAt a t ≠ none ∧ A' (perims t a)) :
    weightedLine W t A = ∑' n, treeSum W n (fun l => if A' l then 1 else 0) t := by
  simp only [treeSum_eq]
  rw [ENNReal.tsum_comm, weightedLine]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single a.length fun n hn => ite_eq_right fun h' => hn h'.1.symm]
  by_cases h1 : nodeAt a t = none
  · rw [ite_eq_right fun h' => ((h a).1 h').1 h1, ite_eq_right fun h' => h'.2 h1]
  · rw [ite_eq_left (show a.length = a.length ∧ nodeAt a t ≠ none from ⟨rfl, h1⟩)]
    by_cases h2 : A' (perims t a)
    · rw [ite_eq_left ((h a).2 ⟨h1, h2⟩), ite_eq_left h2, one_mul]
    · rw [ite_eq_right fun h' => h2 ((h a).1 h').2, ite_eq_right h2, zero_mul]

/-- Mean volume of a stopping line. -/
theorem mean_line (hone : ∀ q, ∑' t, treeAtom q t = 1)
    (hV : ∀ p > 0, 0 < meanVolume p ∧ meanVolume p < ∞) (p : ℕ) (hp : 0 < p)
    (A : RecursionTree → List ℕ → Prop) (A' : List ℕ → Prop)
    (h : ∀ t a, A t a ↔ nodeAt a t ≠ none ∧ A' (perims t a)) :
    ∫⁻ t, weightedLine meanVolume t (A t) ∂ treeLaw p =
      meanVolume p * ∑' n, pathSum K n (fun l => if A' l then 1 else 0) p := by
  rw [lintegral_tree]
  simp only [fun t => weightedLine_eq meanVolume t (A t) A' (h t), ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun n => many_to_one hone hV n _ p hp

theorem perims_split (t : RecursionTree) (a : List ℕ) :
    perims t a = ((List.range a.length).map fun i => nodePerimeter t (a.take i)) ++
      [nodePerimeter t a] := by
  simp [perims, List.range_succ]

theorem hone_of (h : ∀ p, IsProbabilityMeasure (treeLaw p)) (q : ℕ) :
    ∑' t, treeAtom q t = 1 := by
  have := lintegral_tree q fun _ => 1
  rw [lintegral_one, (h q).measure_univ] at this
  simpa using this.symm

end CriticalFK.P390
