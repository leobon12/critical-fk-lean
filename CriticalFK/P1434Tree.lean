import CriticalFK.P526Disk
import CriticalFK.P526Life

/-! P1434: P526's first moment over the recursion tree, for an arbitrary mark which is read
from the word of a node. The proofs are those of `P526.short_nodes`, `P526.tree_lifetimes`,
`P526.disk_lifetimes`, `P526.lifetimes_central`; only the mark is a variable. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
namespace CriticalFK.P1434
open F14 S19 P526

/-- The node has perimeter above `m` and its word is in the set belonging to its perimeter. -/
def MarkNode (A : ℕ → Set Word) (m : ℝ) : RecursionTree → Prop
  | .node q w _ => m < q ∧ w ∈ A q

theorem MarkNode.mono {A : ℕ → Set Word} {m m' : ℝ} (h : m' ≤ m) {s : RecursionTree}
    (hs : MarkNode A m s) : MarkNode A m' s := by
  obtain ⟨q, w, ts⟩ := s
  exact ⟨h.trans_lt hs.1, hs.2⟩

/-- First moment of the marked nodes before the first crossing. -/
theorem mark_nodes {A : ℕ → Set Word} {ε P : ℝ} (hP : 0 < P) (K : ℕ)
    (h : ∀ q : ℕ, P * Real.exp (-(K+1:ℝ)) < q →
      (∑' w : Word, if w ∈ A q then wordMass q w else 0) ≤ ENNReal.ofReal ε)
    (p : ℕ) (hp : 0 < p) :
    treeLaw p {t | ∃ a s, nodeAt a t = some s ∧ BeforeCrossing P t a ∧ MarkNode A (P * Real.exp (-(K+1:ℝ))) s} ≤
      ENNReal.ofReal ε * ∑ k ∈ Finset.range (K+1), ∫⁻ t, bandCount P k t ∂ treeLaw p := by
  set m := P * Real.exp (-(K+1:ℝ))
  have hm : 0 < m := by positivity
  let X : RecursionTree → ℝ≥0∞ := fun s => if MarkNode A m s then 1 else 0
  let W : ℕ → ℝ≥0∞ := fun q => if m < q then 1 else 0
  let F : List ℕ → ℝ≥0∞ := fun l => if ∀ x ∈ l, (x:ℝ) ≤ P then 1 else 0
  have hX : ∀ q, 0 < q → ∑' t, treeAtom q t * X t ≤ ENNReal.ofReal ε * W q := by
    intro q hq
    by_cases hmq : m < q
    · rw [mark_mean hq X (fun w => if w ∈ A q then 1 else 0)
        (fun w ts => by simp only [X, MarkNode, hmq, true_and])]
      simp only [W, hmq, ite_true, mul_one, mul_ite, mul_zero]
      exact h q hmq
    · rw [mark_mean hq X (fun _ => 0) (fun w ts => by simp only [X, MarkNode, hmq, false_and, ite_false])]
      simp
  have hbefore : ∀ t a, BeforeCrossing P t a ↔ nodeAt a t ≠ none ∧ ∀ x ∈ P390.perims t a, (x:ℝ) ≤ P :=
    fun t a => P390.before_iff P t a
  have key : ∀ t, ({t | ∃ a s, nodeAt a t = some s ∧ BeforeCrossing P t a ∧ MarkNode A m s} :
      Set RecursionTree).indicator 1 t ≤ ∑' n, nodeSum X n F t := by
    intro t
    by_cases ht : t ∈ {t | ∃ a s, nodeAt a t = some s ∧ BeforeCrossing P t a ∧ MarkNode A m s}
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
  calc treeLaw p _ = ∫⁻ t, ({t | ∃ a s, nodeAt a t = some s ∧ BeforeCrossing P t a ∧ MarkNode A m s} :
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

/-- The recursion tree in a window: P10.6 (first crossing, band counts) and the word estimate. -/
theorem tree_marks (hP : S19.P10_6) {A₀ : ℝ → ℕ → Set Word}
    (h3 : ∀ θ > 0, ∃ ρ > 0, ∀ᶠ p : ℕ in atTop,
      (∑' w : Word, if w ∈ A₀ ρ p then wordMass p w else 0) ≤ ENNReal.ofReal θ) {a b w : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hw : 0 < w) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ᶠ n in atTop, ∀ p, PerimeterWindow a b n p →
      treeLaw p {t | ∃ α s, nodeAt α t = some s ∧ MarkNode (A₀ ρ) (w * S03.B n) s} ≤ ENNReal.ofReal η := by
  obtain ⟨C, hbC, hC⟩ := hP.1 a b ha hab (η/2) (half_pos hη)
  have hC0 : 0 < C := ha.trans_le (hab.trans hbC.le)
  obtain ⟨δ₀, hδ₀, h2⟩ := hP.2.1 a b C ha hab hbC
  obtain ⟨A, hA, h2⟩ := h2 (δ₀/2) ⟨half_pos hδ₀, half_lt_self hδ₀⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, C * Real.exp (-(K+1:ℝ)) ≤ w := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)).const_mul C
    rw [mul_zero] at h
    exact (h.eventually (ge_mem_nhds hw)).exists
  set S : ℝ := ∑ k ∈ Finset.range (K+1), A * Real.exp ((2 + δ₀/2) * k)
  have hS : 0 < S := Finset.sum_pos (fun k _ => by positivity) ⟨0, by simp⟩
  set D := η / (2 * S)
  have hD : 0 < D := by positivity
  have hρS : D * S ≤ η/2 := le_of_eq (by simp only [D]; field_simp)
  obtain ⟨ρ, hρ, h3⟩ := h3 D hD
  obtain ⟨N, hN⟩ := eventually_atTop.mp h3
  refine ⟨ρ, hρ, ?_⟩
  have hBt : ∀ᶠ n in atTop, (N:ℝ) / (C * Real.exp (-(K+1:ℝ))) + 1 ≤ S03.B n := P70.B_tendsto.eventually_ge_atTop _
  filter_upwards [hC C le_rfl, h2, hBt] with n hC h2 hB p hp
  have hu : 0 < C * Real.exp (-(K+1:ℝ)) := by positivity
  have hB0 : 0 < S03.B n := by
    have : 0 ≤ (N:ℝ) / (C * Real.exp (-(K+1:ℝ))) := by positivity
    linarith
  set P := C * S03.B n
  have hP0 : 0 < P := by positivity
  have hm : P * Real.exp (-(K+1:ℝ)) ≤ w * S03.B n := by
    calc _ = C * Real.exp (-(K+1:ℝ)) * S03.B n := by ring
      _ ≤ _ := by gcongr
  have hNP : (N:ℝ) ≤ P * Real.exp (-(K+1:ℝ)) := by
    have h := (div_le_iff₀ hu).mp ((le_add_of_nonneg_right zero_le_one).trans hB)
    calc _ ≤ _ := h
      _ = _ := by ring
  have h5 := mark_nodes (A := A₀ ρ) (ε := D) hP0 K (fun q hq => hN q (by exact_mod_cast (hNP.trans hq.le))) p hp.1
  have hsub : {t | ∃ α s, nodeAt α t = some s ∧ MarkNode (A₀ ρ) (w * S03.B n) s} ⊆
      {t | ∃ α, FirstCrossing P t α} ∪
      {t | ∃ α s, nodeAt α t = some s ∧ BeforeCrossing P t α ∧ MarkNode (A₀ ρ) (P * Real.exp (-(K+1:ℝ))) s} := by
    rintro t ⟨α, s, hs, hsh⟩
    by_cases h : BeforeCrossing P t α
    · exact Or.inr ⟨α, s, hs, h, hsh.mono hm⟩
    · exact Or.inl (P1259.crossing_exists (by rw [hs]; exact Option.some_ne_none s) h)
  have h6 : ENNReal.ofReal (D) * ∑ k ∈ Finset.range (K+1), ∫⁻ t, bandCount P k t ∂ treeLaw p ≤
      ENNReal.ofReal (η/2) := by
    calc _ ≤ ENNReal.ofReal (D) * ENNReal.ofReal S := by
          gcongr
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
          exact Finset.sum_le_sum fun k _ => h2 p hp k
      _ = ENNReal.ofReal (D * S) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hρS
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (hC p hp) (h5.trans h6)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Codes with a node above the level `m` whose word is marked. -/
def MarkCode (A : ℕ → Set Word) (m : ℝ) : Set DiskCode :=
  {d | ∃ e ∈ P1259.codeNodes (d.nodes+1) d, m < e.perimeter ∧
    (balancedSegment e).word ∈ A e.perimeter}

/-- From the recursion tree to the critical disk. -/
theorem disk_of_tree (A : ℕ → Set Word) (m : ℝ) (p : ℕ) :
    I01.diskLaw p {x | I01.diskCode x.1 x.2 ∈ MarkCode A m} ≤
      treeLaw p {t | ∃ α s, nodeAt α t = some s ∧ MarkNode A m s} := by
  rw [← P504.recursion_law p]
  refine le_trans (measure_mono ?_) (Measure.le_map_apply
    (P504.realization_measurable P503.DiskEncoding_of p).2.1.aemeasurable _)
  rintro x ⟨e, he, h1, h2⟩
  obtain ⟨hwf, α, hα⟩ := code_node _ _ (P503.DiskEncoding_of.1 _ x.1 x.2).1 e he
  refine ⟨α, _, hα, ?_⟩
  rw [P504.recursion_eq e hwf]
  exact ⟨h1, h2⟩

/-- The marks of nodes of perimeter above `C B n` (all words). -/
def High (C : ℝ) (n : ℕ) (q : ℕ) : Set Word := {_w | C * S03.B n < q}

/-- No node of the tree has a much larger perimeter than the root. -/
theorem tree_high (hP : S19.P10_6) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (m : ℕ → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ p, PerimeterWindow a b n p →
      treeLaw p {t | ∃ α s, nodeAt α t = some s ∧ MarkNode (High C n) (m n) s} ≤ ENNReal.ofReal η := by
  obtain ⟨C, hbC, hC⟩ := hP.1 a b ha hab η hη
  refine ⟨C, ha.trans_le (hab.trans hbC.le), ?_⟩
  filter_upwards [hC C le_rfl] with n h p hp
  refine (measure_mono ?_).trans (h p hp)
  rintro t ⟨α, s, hs, hm⟩
  refine P1259.crossing_exists (a := α) (by rw [hs]; exact Option.some_ne_none s) fun h => ?_
  have h1 := h.2 α.length le_rfl
  obtain ⟨q, w, ts⟩ := s
  rw [List.take_length] at h1
  have h2 : nodePerimeter t α = q := by simp [nodePerimeter, hs, RecursionTree.perimeter]
  rw [h2] at h1
  exact absurd (show C * S03.B n < q from hm.2) (not_lt.2 h1)

end CriticalFK.P1434
