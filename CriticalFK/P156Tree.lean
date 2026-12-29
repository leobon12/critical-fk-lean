import CriticalFK.P156Readout
import CriticalFK.S07DefsRecursiveLaws

/-! The tree of the downward jumps: nodes, labels and lengths, for one sample. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open S07

variable {c s : ℝ} {w : RecursiveInput × ST3.LoopCollection}

/-- Length path of the node with the given jump labels. -/
abbrev pth (c : ℝ) (a : List ℕ) (w : RecursiveInput × ST3.LoopCollection) : CornerPath :=
  branchPath (jumpBranch c w a)

/-- All labels are labels of downward jumps. -/
def Ng (c : ℝ) (a : List ℕ) : Set (RecursiveInput × ST3.LoopCollection) :=
  {w | ∀ i, (h : i < a.length) → negativeJump (pth c (a.take i) w) a[i]}

lemma Ng_nil (c : ℝ) : Ng c [] = univ := eq_univ_of_forall fun _ i h => absurd h (by simp)

lemma Ng_snoc (c : ℝ) (a : List ℕ) (k : ℕ) :
    Ng c (a ++ [k]) = {w | negativeJump (pth c a w) k} ∩ Ng c a := by
  ext w
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · have := h a.length (by simp)
      simpa using this
    · have := h i (by simp; omega)
      rwa [List.take_append_of_le_length hi.le, List.getElem_append_left hi] at this
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_or_ge i a.length with h | h
    · rw [List.take_append_of_le_length h.le, List.getElem_append_left h]; exact h2 i h
    · have : i = a.length := by simp at hi; omega
      subst this
      simpa using h1

lemma Ng_past (c : ℝ) (a : List ℕ) : MeasurableSet[ancestorJumpPast c a] (Ng c a) := by
  refine ⟨{y | ∀ i, (h : i < a.length) → negativeJump (y ⟨i, h⟩) a[i]}, ?_, rfl⟩
  simp only [ofPred_forall]
  refine .iInter fun i => .iInter fun h => ?_
  change MeasurableSet ((fun y : Fin a.length → CornerPath => y ⟨i, h⟩) ⁻¹' {v | negativeJump v a[i]})
  exact measurable_pi_apply _ (measurableSet_negative a[i])

lemma jumpNode_snoc (c : ℝ) (w : RecursiveInput × ST3.LoopCollection) (a : List ℕ) (k : ℕ) :
    jumpNode c w (a ++ [k]) =
      (jumpNode c w a).bind fun v => (cutIndex (treeBranch c w v) k).map fun n => v ++ [n] := by
  simp [jumpNode, List.foldl_append]

lemma jumpBranch_some {a : List ℕ} {v : Node} (h : jumpNode c w a = some v) :
    jumpBranch c w a = treeBranch c w v := by simp only [jumpBranch, h]

lemma nodeLength_snoc (s c : ℝ) (w : RecursiveInput × ST3.LoopCollection) (a : List ℕ) (k : ℕ) :
    nodeLength s c w (a ++ [k]) = jumpSize (pth c a w) k := by
  simp [nodeLength]

/-- A label of the enumeration leads to the component cut at this jump. -/
lemma cut_some {b : CriticalBranch} (hM : MatchedJumps b) {k : ℕ} {j : ℝ≥0 × Side}
    (hk : jumpEnumeration (branchPath b) k = some j) :
    ∃ n ch, cutIndex b k = some n ∧ b.exploration.offspring n = some ch ∧ ch.time = j.1 ∧
      ch.side = toBool j.2 := by
  have hj : IsJump (branchPath b) j := ((P142.isJumpEnumeration.2 _).1 j).2 ⟨k, hk⟩
  have hx : ∃ n ch, b.exploration.offspring n = some ch ∧ ch.time = j.1 ∧ ch.side = toBool j.2 :=
    (hM.2 j hj).exists
  obtain ⟨ch, h⟩ := Nat.find_spec hx
  refine ⟨Nat.find hx, ch, ?_, h⟩
  unfold cutIndex
  simp only [hk]
  exact dite_eq_left hx

lemma descend_snoc (U : Node → ℝ) (r : Node) (j : ℕ) : ∀ (v : Node) (o : Option LaunchState),
    ∀ st', descend U v o (r ++ [j]) = some st' → ∃ st ch, descend U v o r = some st ∧
      st.branch.exploration.offspring j = some ch := by
  induction r with
  | nil =>
    intro v o st' h
    cases o with
    | none => simp [descend] at h
    | some st =>
      cases hc : st.branch.exploration.offspring j with
      | none => simp [descend, hc] at h
      | some ch => exact ⟨st, ch, by simp [descend], hc⟩
  | cons i r ih =>
    intro v o st' h
    cases o with
    | none => simp [descend] at h
    | some st =>
      cases hc : st.branch.exploration.offspring i with
      | none => simp [descend, hc] at h
      | some ch =>
        simp only [List.cons_append, descend, hc] at h ⊢
        exact ih _ _ st' h

/-- What holds almost surely at all nodes reached by downward jumps. -/
def Good (s c : ℝ) (w : RecursiveInput × ST3.LoopCollection) : Prop :=
  ∀ a, w ∈ Ng c a → (jumpNode c w a).isSome ∧
    ((jumpBranch c w a).parent.disk.1.2.2 univ).toReal = nodeLength s c w a ∧
    MatchedJumps (jumpBranch c w a)

/-- Every node whose ancestry has only downward jumps has a list of labels. -/
theorem labels (hw : Good s c w) (v : Node) : (treeStates c w.1 v).isSome →
    (∀ k : ℕ, 0 < k → k ≤ v.length → positiveNode (treeStates c w.1) (v.take k) = false) →
    ∃ a, a.length = v.length ∧ w ∈ Ng c a ∧ jumpNode c w a = some v := by
  induction v using List.reverseRecOn with
  | nil => exact fun _ _ => ⟨[], rfl, by rw [Ng_nil]; trivial, rfl⟩
  | append_singleton v j ih =>
    intro hs hn
    obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨st, ch, h1, h2⟩ := descend_snoc _ v j _ _ st' hst'
    have h1' : treeStates c w.1 v = some st := h1
    obtain ⟨a, ha, hN, hv⟩ := ih (by rw [h1']; rfl) fun k hk hkv => by
      have := hn k hk (by simp; omega)
      rwa [List.take_append_of_le_length hkv] at this
    obtain ⟨-, -, hM⟩ := hw a hN
    have hb : jumpBranch c w a = st.branch := by rw [jumpBranch_some hv]; simp only [treeBranch, h1']
    rw [hb] at hM
    obtain ⟨σ, hσ, hJ, -, hpos⟩ := hM.1 j ch h2
    have hneg : ch.positive = false := by
      have := hn (v ++ [j]).length (by simp) le_rfl
      rw [List.take_length] at this
      simpa [positiveNode, h1', h2] using this
    have hlt : sideJump (branchPath st.branch) σ ch.time < 0 :=
      lt_of_le_of_ne (not_lt.1 fun h => by rw [hpos.2 h] at hneg; simp at hneg) hJ.2.2
    obtain ⟨k, hk⟩ := ((P142.isJumpEnumeration.2 _).1 _).1 hJ
    obtain ⟨n, ch', c1, c2, c3, c4⟩ := cut_some hM hk
    have hnj : n = j := (hM.2 _ hJ).unique ⟨ch', c2, c3, c4⟩ ⟨ch, h2, rfl, hσ.symm⟩
    refine ⟨a ++ [k], by simp [ha], ?_, ?_⟩
    · rw [Ng_snoc]
      refine ⟨?_, hN⟩
      change negativeJump (branchPath (jumpBranch c w a)) k
      rw [hb]; exact ⟨_, hk, hlt⟩
    · rw [jumpNode_snoc, hv, Option.bind_some, ← jumpBranch_some hv, hb, c1, hnj]; rfl

/-- The generation sum over nodes is at most the sum over label lists. -/
theorem generation_le (hw : Good s c w) (p : ℝ) (n : ℕ) :
    generationPower (recursiveTiling c w) p n ≤ ∑' a : {a : List ℕ // a.length = n},
      (Ng c a.1).indicator (fun w => ENNReal.ofReal (nodeLength s c w a.1 ^ p)) w := by
  set g : {a : List ℕ // a.length = n} → ℝ≥0∞ := fun a =>
    (Ng c a.1).indicator (fun w => ENNReal.ofReal (nodeLength s c w a.1 ^ p)) w with hg
  calc generationPower (recursiveTiling c w) p n
      ≤ ∑' v : {v : Node // v.length = n}, ∑' a, if jumpNode c w a.1 = some v.1 then g a else 0 := by
        refine ENNReal.tsum_le_tsum fun v => ?_
        split_ifs with h
        · obtain ⟨h1, h2⟩ := h
          have h1' : (treeStates c w.1 v.1).isSome = true := h1
          obtain ⟨a, ha, hN, hv⟩ := labels hw v.1 h1' fun k hk hkv => h2 k hk (hkv.trans_eq v.2)
          refine le_trans ?_ (ENNReal.le_tsum (⟨a, ha.trans v.2⟩ : {a : List ℕ // a.length = n}))
          rw [ite_eq_left hv]
          simp only [hg, indicator_of_mem hN]
          refine le_of_eq ?_
          congr 2
          obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 h1'
          rw [← (hw a hN).2.1, jumpBranch_some hv]
          change recursivePerimeter (treeStates c w.1) v.1 = _
          simp only [recursivePerimeter, treeBranch, hst]
        · exact zero_le
    _ = ∑' a, ∑' v : {v : Node // v.length = n}, if jumpNode c w a.1 = some v.1 then g a else 0 :=
        ENNReal.tsum_comm
    _ ≤ ∑' a, g a := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases h : ∃ v : {v : Node // v.length = n}, jumpNode c w a.1 = some v.1
        · obtain ⟨v, hv⟩ := h
          rw [tsum_eq_single v fun v' hv' => ite_eq_right fun h' =>
            hv' (Subtype.ext (Option.some_injective _ (h'.symm.trans hv)))]
          rw [ite_eq_left hv]
        · have : ∀ v : {v : Node // v.length = n}, (if jumpNode c w a.1 = some v.1 then g a else 0) = 0 :=
            fun v => ite_eq_right fun h' => h ⟨v, h'⟩
          simp [this]

end CriticalFK.P156
