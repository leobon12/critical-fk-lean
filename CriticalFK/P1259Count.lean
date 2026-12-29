import CriticalFK.P1253
import CriticalFK.P504

/-! P1259: the number of codes of the balanced recursion above a perimeter level is at most the number
of tree occurrences; for a critical disk in a perimeter window it is tight (Proposition 10.6). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1259
open I01 F14 S19

/-- The preorder of codes, without their embeddings. -/
def codeNodes : ℕ → DiskCode → List DiskCode
  | 0, _ => []
  | fuel+1, d => d :: (recursiveChildren d).flatMap (codeNodes fuel)

/-- Codes with positive perimeter and property `Q`, counted by the recursion list. -/
def codeCount (Q : ℕ → Prop) (d : DiskCode) : ℕ :=
  ((codeNodes (d.nodes+1) d).filter (fun e => 0 < e.perimeter ∧ Q e.perimeter)).length

def addressCount (Q : ℕ → Prop) (d : DiskCode) : ℝ≥0∞ :=
  ∑' a : List ℕ, match codeAt a d with
    | none => 0
    | some e => if 0 < e.perimeter ∧ Q e.perimeter then 1 else 0

theorem tsum_address (f : List ℕ → ℝ≥0∞) :
    ∑' a, f a = f [] + ∑' i : ℕ, ∑' a : List ℕ, f (i :: a) := P390.tsum_list f

theorem list_sum_le (l : List DiskCode) (g : DiskCode → ℝ≥0∞) :
    (l.map g).sum ≤ ∑' i : ℕ, match l[i]? with | none => 0 | some e => g e := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [List.map_cons, List.sum_cons, List.getElem?_cons_zero, List.getElem?_cons_succ]
    exact add_le_add le_rfl ih

theorem count_le_address (Q : ℕ → Prop) (fuel : ℕ) (d : DiskCode) :
    (((codeNodes fuel d).filter (fun e => 0 < e.perimeter ∧ Q e.perimeter)).length : ℝ≥0∞) ≤
      addressCount Q d := by
  induction fuel generalizing d with
  | zero => simp [codeNodes]
  | succ fuel ih =>
    rw [addressCount, tsum_address]
    have h1 : (((codeNodes (fuel+1) d).filter
        (fun e => 0 < e.perimeter ∧ Q e.perimeter)).length : ℝ≥0∞) =
        (if 0 < d.perimeter ∧ Q d.perimeter then 1 else 0) +
          (((recursiveChildren d).map fun e => (((codeNodes fuel e).filter
            (fun e => 0 < e.perimeter ∧ Q e.perimeter)).length : ℝ≥0∞))).sum := by
      rw [codeNodes, List.filter_cons, List.filter_flatMap]
      have h2 : ((((recursiveChildren d).flatMap fun e => (codeNodes fuel e).filter
          (fun e => 0 < e.perimeter ∧ Q e.perimeter))).length : ℝ≥0∞) =
          (((recursiveChildren d).map fun e => (((codeNodes fuel e).filter
            (fun e => 0 < e.perimeter ∧ Q e.perimeter)).length : ℝ≥0∞))).sum := by
        induction recursiveChildren d with
        | nil => simp
        | cons b l ihl =>
          rw [List.flatMap_cons, List.length_append, Nat.cast_add, ihl, List.map_cons, List.sum_cons]
      rw [← h2]
      split_ifs with h h' h'
      · rw [List.length_cons]; push_cast; rw [add_comm]
      · simp_all
      · simp_all
      · simp
    rw [h1]
    refine add_le_add le_rfl (((List.sum_le_sum fun e _ => ih e)).trans
      ((list_sum_le _ (addressCount Q)).trans (ENNReal.tsum_le_tsum fun i => ?_)))
    cases h : (recursiveChildren d)[i]? with
    | none => simp
    | some e => simp [addressCount, codeAt, h]

/-- Occurrences of the tree with property `Q`. -/
def treeCount (Q : ℕ → Prop) (t : RecursionTree) : ℝ≥0∞ :=
  ∑' a : List ℕ, if nodeAt a t ≠ none ∧ 0 < nodePerimeter t a ∧ Q (nodePerimeter t a) then 1 else 0

theorem address_eq_tree (Q : ℕ → Prop) (d : DiskCode) (t : RecursionTree)
    (h : ∀ a, (codeAt a d).map DiskCode.perimeter = (nodeAt a t).map RecursionTree.perimeter) :
    addressCount Q d = treeCount Q t := by
  refine tsum_congr fun a => ?_
  have ha := h a
  unfold nodePerimeter
  cases hc : codeAt a d <;> cases hn : nodeAt a t <;> simp_all

theorem count_le_tree (Q : ℕ → Prop) {p : ℕ} (x : S03.Disk p × (ℕ → Bool)) :
    (codeCount Q (diskCode x.1 x.2) : ℝ≥0∞) ≤ treeCount Q ((diskRealization p).recursion x) :=
  (count_le_address Q _ _).trans
    (address_eq_tree Q _ _ (P504.tape_pathwise p x).2.2.2.2.2.2.2.2.2.2.1).le

/-- An address above the barrier has a first crossing on its line. -/
theorem crossing_exists {P : ℝ} {t : RecursionTree} {a : List ℕ} (ha : nodeAt a t ≠ none)
    (h : ¬ BeforeCrossing P t a) : ∃ b, FirstCrossing P t b := by
  have h1 : ∃ i, i ≤ a.length ∧ P < (nodePerimeter t (a.take i) : ℝ) := by
    by_contra hc; push Not at hc
    exact h ⟨ha, hc⟩
  obtain ⟨hi, hP⟩ := Nat.find_spec h1
  have pre : ∀ (a : List ℕ) (t : RecursionTree) (i : ℕ), nodeAt a t ≠ none →
      nodeAt (a.take i) t ≠ none := by
    intro a
    induction a with
    | nil => intro t i h; simpa using h
    | cons j a ih =>
      intro t i h
      cases i with
      | zero => simp [nodeAt]
      | succ i =>
        obtain ⟨p, w, ts⟩ := t
        rw [List.take_succ_cons]
        simp only [nodeAt] at h ⊢
        cases hj : ts[j]? with
        | none => simp [hj] at h
        | some s => rw [hj] at h; exact ih s i h
  refine ⟨a.take (Nat.find h1), pre a t _ ha, hP, fun j hj => ?_⟩
  rw [List.length_take] at hj
  have hj' : j < Nat.find h1 := hj.trans_le (min_le_left _ _)
  rw [List.take_take, min_eq_left hj'.le]
  by_contra hc
  exact Nat.find_min h1 hj' ⟨hj'.le.trans hi, not_le.mp hc⟩

/-- Below the barrier the level `u e^{-(K+1)}` is contained in finitely many bands. -/
theorem band_exists {P u : ℝ} {K N q : ℕ} (hq : 0 < q) (hP : 0 < P) (hqP : (q : ℝ) ≤ P)
    (hN : P * Real.exp (-(N : ℝ)) ≤ u * Real.exp (-(K + 1 : ℝ)))
    (hu : u * Real.exp (-(K + 1 : ℝ)) < q) : ∃ k < N, InPerimeterBand P k q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h0 : 0 ≤ Real.log (P / q) := Real.log_nonneg ((one_le_div hq0).2 hqP)
  have e : (q : ℝ) = P * Real.exp (-Real.log (P / q)) := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  refine ⟨⌊Real.log (P / q)⌋₊, ?_, hq, ?_, ?_⟩
  · rw [Nat.floor_lt h0]
    by_contra hc
    have : (q : ℝ) ≤ P * Real.exp (-(N : ℝ)) := by
      rw [e]; gcongr; exact not_lt.1 hc
    linarith
  · conv_rhs => rw [e]
    have := Nat.lt_floor_add_one (Real.log (P / q))
    gcongr
  · conv_lhs => rw [e]
    have := Nat.floor_le h0
    gcongr

theorem treeCount_le {P u : ℝ} {K N : ℕ} (hP : 0 < P)
    (hN : P * Real.exp (-(N : ℝ)) ≤ u * Real.exp (-(K + 1 : ℝ))) (t : RecursionTree)
    (ht : ¬ ∃ a, FirstCrossing P t a) :
    treeCount (fun q => u * Real.exp (-(K + 1 : ℝ)) < q) t ≤
      ∑ k ∈ Finset.range N, bandCount P k t := by
  unfold treeCount bandCount
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun a => ?_
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    have hb : BeforeCrossing P t a := by
      by_contra hc; exact ht (crossing_exists h1 hc)
    have hq : (nodePerimeter t a : ℝ) ≤ P := by
      have := hb.2 a.length le_rfl; rwa [List.take_length] at this
    obtain ⟨k, hk, hk'⟩ := band_exists h2 hP hq hN h3
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.2 hk))
    rw [ite_eq_left ⟨hb, hk'⟩]
  · exact zero_le

/-- **Tight counts for one critical disk**, uniformly in the window of initial perimeters. -/
theorem disk_tail (h : S19.P10_6) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (K : ℕ) {η : ℝ}
    (hη : 0 < η) : ∃ M : ℕ, ∀ᶠ n in atTop, ∀ p, PerimeterWindow a b n p →
      diskLaw p {x | M < codeCount (fun q => S03.B n * Real.exp (-(K + 1 : ℝ)) < q)
        (diskCode x.1 x.2)} ≤ ENNReal.ofReal η := by
  obtain ⟨C₀, hC₀, h1⟩ := h.1 a b ha hab (η / 2) (half_pos hη)
  have hC : 0 < C₀ := ha.trans (hab.trans_lt hC₀)
  obtain ⟨δ₀, hδ₀, h2⟩ := h.2.1 a b C₀ ha hab hC₀
  obtain ⟨A, hA, h2⟩ := h2 (δ₀ / 2) ⟨half_pos hδ₀, half_lt_self hδ₀⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.log C₀ + (K + 1))
  have hN' : C₀ * Real.exp (-(N : ℝ)) ≤ Real.exp (-(K + 1 : ℝ)) := by
    conv_lhs => rw [← Real.exp_log hC, ← Real.exp_add]
    apply Real.exp_le_exp.2; linarith
  set S : ℝ := ∑ k ∈ Finset.range N, A * Real.exp ((2 + δ₀ / 2) * k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (S / (η / 2))
  refine ⟨M, ?_⟩
  filter_upwards [h1 C₀ le_rfl, h2] with n h1 h2 p hp
  have hB : 0 < S03.B n := by
    by_contra hc
    have h3 : (0 : ℝ) < p := by exact_mod_cast hp.1
    nlinarith [hp.2.2, not_lt.1 hc, ha.trans_le hab]
  have hP : 0 < C₀ * S03.B n := by positivity
  have hD := P504.D10_2_of p
  have hlaw : (diskLaw p).map (diskRealization p).recursion = treeLaw p := hD.2.2.2.2.2.2
  have hm : Measurable (diskRealization p).recursion := hD.2.1
  set Q : ℕ → Prop := fun q => S03.B n * Real.exp (-(K + 1 : ℝ)) < q
  have hsub : {x | M < codeCount Q (diskCode x.1 x.2)} ⊆ (diskRealization p).recursion ⁻¹'
      ({t | ∃ a, FirstCrossing (C₀ * S03.B n) t a} ∪
        {t | ((M + 1 : ℕ) : ℝ≥0∞) ≤ ∑ k ∈ Finset.range N, bandCount (C₀ * S03.B n) k t}) := by
    intro x hx
    by_cases hc : ∃ a, FirstCrossing (C₀ * S03.B n) ((diskRealization p).recursion x) a
    · exact Or.inl hc
    · refine Or.inr (le_trans ?_ ((count_le_tree Q x).trans
        (treeCount_le hP (by rw [mul_right_comm, mul_comm]; gcongr) _ hc)))
      exact_mod_cast hx
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply hm .of_discrete, hlaw]
  refine (measure_union_le _ _).trans ?_
  have h3 : treeLaw p {t | ((M + 1 : ℕ) : ℝ≥0∞) ≤
      ∑ k ∈ Finset.range N, bandCount (C₀ * S03.B n) k t} ≤ ENNReal.ofReal (η / 2) := by
    have h4 := mul_meas_ge_le_lintegral₀ (μ := treeLaw p)
      (f := fun t => ∑ k ∈ Finset.range N, bandCount (C₀ * S03.B n) k t)
      Measurable.of_discrete.aemeasurable ((M + 1 : ℕ) : ℝ≥0∞)
    have h5 : ∫⁻ t, ∑ k ∈ Finset.range N, bandCount (C₀ * S03.B n) k t ∂treeLaw p ≤
        ENNReal.ofReal S := by
      rw [lintegral_finsetSum _ fun _ _ => Measurable.of_discrete, hS,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      exact Finset.sum_le_sum fun k _ => h2 p hp k
    have h6 : ENNReal.ofReal S ≤ ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ (half_pos hη)] at hM
      push_cast; nlinarith
    exact (ENNReal.mul_le_mul_iff_right (by simp) (ENNReal.natCast_ne_top _)).1
      ((h4.trans h5).trans h6)
  calc _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add (h1 p hp) h3
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-! The embedded recursion reads the same codes. -/
variable {n : ℕ+} {M : ST1.Decorated n}

theorem children_codes (z : EmbeddedCode M) (hz : P1253.Good z) :
    (balancedChildren z).map Prod.fst = recursiveChildren z.1 := by
  have h := (P1253.fillings_good z.1.perimeter (segmentBudget z.1.perimeter) z.1 z.2 hz).1
  unfold balancedChildren recursiveChildren balancedSegment
  rw [← h, List.filter_map]
  rfl

theorem nodes_codes (fuel : ℕ) (z : EmbeddedCode M) (hz : P1253.Good z)
    (hp : 0 < z.1.perimeter) : (balancedNodes fuel z).map Prod.fst = codeNodes fuel z.1 := by
  induction fuel generalizing z with
  | zero => rfl
  | succ fuel ih =>
    rw [balancedNodes, codeNodes, List.map_cons, ← children_codes z hz, List.map_flatMap,
      List.flatMap_map]
    congr 1
    refine List.flatMap_congr fun y hy => ?_
    obtain ⟨h1, h2, -⟩ := P1253.children_good z hz hp y hy
    exact ih y h1 h2

end CriticalFK.P1259
