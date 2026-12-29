import CriticalFK.P156Tree
import CriticalFK.S07DefsRecursiveLaws

/-! All nodes of the tree, addressed by the labels of the jumps, for one sample. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P158
open S07 P156

variable {c s : ℝ} {w : RecursiveInput × ST3.LoopCollection}

lemma lj_ne (v : CornerPath) (n : ℕ) : lj n v ≠ 0 ↔ ∃ j, jumpEnumeration v n = some j := by
  unfold lj
  rcases h : jumpEnumeration v n with _ | j
  · simp
  · have := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨n, h⟩
    simpa using this.2.2

/-- All labels are labels of jumps. -/
def Lb (c : ℝ) (a : List ℕ) : Set (RecursiveInput × ST3.LoopCollection) :=
  {w | ∀ i, (h : i < a.length) → lj a[i] (pth c (a.take i) w) ≠ 0}

lemma Lb_nil (c : ℝ) : Lb c [] = univ := eq_univ_of_forall fun _ i h => absurd h (by simp)

lemma Lb_snoc (c : ℝ) (a : List ℕ) (k : ℕ) :
    Lb c (a ++ [k]) = {w | lj k (pth c a w) ≠ 0} ∩ Lb c a := by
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

lemma measurableSet_lj (k : ℕ) : MeasurableSet {v : CornerPath | lj k v ≠ 0} :=
  (measurable_lj k (measurableSet_singleton 0)).compl

lemma Lb_past (c : ℝ) (a : List ℕ) : MeasurableSet[ancestorJumpPast c a] (Lb c a) := by
  refine ⟨{y | ∀ i, (h : i < a.length) → lj a[i] (y ⟨i, h⟩) ≠ 0}, ?_, rfl⟩
  simp only [ofPred_forall]
  refine .iInter fun i => .iInter fun h => ?_
  change MeasurableSet ((fun y : Fin a.length → CornerPath => y ⟨i, h⟩) ⁻¹' {v | lj a[i] v ≠ 0})
  exact measurable_pi_apply _ (measurableSet_lj a[i])

/-- What holds almost surely at all nodes. -/
def Alg (s c : ℝ) (w : RecursiveInput × ST3.LoopCollection) : Prop :=
  ∀ a, w ∈ Lb c a → (jumpNode c w a).isSome ∧
    ((jumpBranch c w a).parent.disk.1.2.2 univ).toReal = nodeLength s c w a ∧
    MatchedJumps (jumpBranch c w a)

/-- One more generation. -/
theorem descend_append (U : Node → ℝ) (r : Node) (j : ℕ) : ∀ (v : Node) (o : Option LaunchState),
    descend U v o (r ++ [j]) = (descend U v o r).bind fun st =>
      (st.branch.exploration.offspring j).map fun ch => childLaunch st ch (U (v ++ r ++ [j])) := by
  induction r with
  | nil =>
    intro v o
    cases o with
    | none => simp [descend]
    | some st => cases hc : st.branch.exploration.offspring j <;> simp [descend, hc]
  | cons i r ih =>
    intro v o
    cases o with
    | none => simp [descend]
    | some st =>
      cases hc : st.branch.exploration.offspring i with
      | none => simp [descend, hc]
      | some ch =>
        simp only [List.cons_append, descend, hc]
        rw [ih]
        simp [List.append_assoc]

theorem states_snoc (v : Node) (j : ℕ) : treeStates c w.1 (v ++ [j]) = (treeStates c w.1 v).bind fun st =>
    (st.branch.exploration.offspring j).map fun ch => childLaunch st ch (w.1.2.2 (v ++ [j])) := by
  simpa [treeStates, recursiveStates] using
    descend_append w.1.2.2 v j [] (some (initialLaunch (freshMarked w.1.1 (w.1.2.2 [])) c w.1.2.1))

/-- Every state is the readout of a sample. -/
theorem state_cut (v : Node) : ∀ st, treeStates c w.1 v = some st →
    ∃ p : CutSample, st.branch = cutReadout 2 p := by
  induction v using List.reverseRecOn with
  | nil =>
    intro st h
    exact ⟨_, congrArg LaunchState.branch (Option.some.inj h).symm⟩
  | append_singleton v j _ =>
    intro st h
    rw [states_snoc] at h
    obtain ⟨st', -, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ch, -, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact ⟨_, rfl⟩

/-- The label of a jump leads to one child, which carries the payload of the jump. -/
theorem label_child {b : CriticalBranch} (hM : MatchedJumps b) {k : ℕ} (hk : lj k (branchPath b) ≠ 0) :
    ∃ j n ch, jumpEnumeration (branchPath b) k = some j ∧ cutIndex b k = some n ∧
      b.exploration.offspring n = some ch ∧ ch.time = j.1 ∧ ch.side = toBool j.2 ∧
      ∀ f, branchJumpPayload b j f = f ch.disk := by
  obtain ⟨j, hj⟩ := (lj_ne _ _).1 hk
  have hJ : IsJump (branchPath b) j := ((P142.isJumpEnumeration.2 _).1 j).2 ⟨k, hj⟩
  have hx : ∃ n ch, b.exploration.offspring n = some ch ∧ ch.time = j.1 ∧ ch.side = toBool j.2 :=
    (hM.2 j hJ).exists
  obtain ⟨ch, h, h1, h2⟩ := Nat.find_spec hx
  refine ⟨j, Nat.find hx, ch, hj, ?_, h, h1, h2, fun f => ?_⟩
  · unfold cutIndex; simp only [hj]; exact dite_eq_left hx
  · have e : S05.cutAt b.exploration j.1 (toBool j.2) = some ch := by
      unfold S05.cutAt; rw [dite_eq_left hx]; exact h
    unfold branchJumpPayload S05.jumpPayload
    simp only [e]

/-- Every child is reached by one label. -/
theorem child_label {b : CriticalBranch} (hM : MatchedJumps b) {n : ℕ} {ch : S05.PinchDisk S05.D}
    (h : b.exploration.offspring n = some ch) : ∃ k, lj k (branchPath b) ≠ 0 ∧ cutIndex b k = some n := by
  obtain ⟨σ, hσ, hJ, -, -⟩ := hM.1 n ch h
  obtain ⟨k, hk⟩ := ((P142.isJumpEnumeration.2 _).1 _).1 hJ
  have h0 : lj k (branchPath b) ≠ 0 := (lj_ne _ _).2 ⟨_, hk⟩
  obtain ⟨m, ch', c1, c2, c3, c4⟩ := cut_some hM hk
  have : m = n := (hM.2 _ hJ).unique ⟨ch', c2, c3, c4⟩ ⟨ch, h, rfl, hσ.symm⟩
  exact ⟨k, h0, this ▸ c1⟩

/-- Two labels of one child are equal. -/
theorem label_inj {b : CriticalBranch} (hM : MatchedJumps b) {k k' n : ℕ} (hk : lj k (branchPath b) ≠ 0)
    (hk' : lj k' (branchPath b) ≠ 0) (h : cutIndex b k = some n) (h' : cutIndex b k' = some n) : k = k' := by
  obtain ⟨j, m, ch, a1, a2, a3, a4, a5, -⟩ := label_child hM hk
  obtain ⟨j', m', ch', b1, b2, b3, b4, b5, -⟩ := label_child hM hk'
  have e1 : m = n := Option.some.inj (a2.symm.trans h)
  have e2 : m' = n := Option.some.inj (b2.symm.trans h')
  subst e1; subst e2
  have e3 : ch = ch' := Option.some.inj (a3.symm.trans b3)
  subst e3
  have e4 : j = j' := by
    refine Prod.ext (a4.symm.trans b4) ?_
    have := a5.symm.trans b5
    revert this
    cases j.2 <;> cases j'.2 <;> simp [S07.toBool]
  subst e4
  exact (P142.isJumpEnumeration.2 _).2 _ _ _ a1 b1

/-- The node with one more label. -/
theorem node_snoc (hw : Alg s c w) {a : List ℕ} {v : Node} {st : LaunchState} (ha : w ∈ Lb c a)
    (hv : jumpNode c w a = some v) (hst : treeStates c w.1 v = some st) :
    jumpBranch c w a = st.branch ∧ ∀ k, lj k (pth c a w) ≠ 0 → ∃ n ch, cutIndex st.branch k = some n ∧
      st.branch.exploration.offspring n = some ch ∧ jumpNode c w (a ++ [k]) = some (v ++ [n]) ∧
      treeStates c w.1 (v ++ [n]) = some (childLaunch st ch (w.1.2.2 (v ++ [n]))) ∧
      jumpBranch c w (a ++ [k]) = (childLaunch st ch (w.1.2.2 (v ++ [n]))).branch := by
  have hb : jumpBranch c w a = st.branch := by rw [jumpBranch_some hv]; simp only [treeBranch, hst]
  refine ⟨hb, fun k hk => ?_⟩
  have hM := (hw a ha).2.2
  unfold pth at hk
  rw [hb] at hM hk
  obtain ⟨-, n, ch, -, h2, h3, -⟩ := label_child hM hk
  have h4 : jumpNode c w (a ++ [k]) = some (v ++ [n]) := by
    rw [jumpNode_snoc, hv, Option.bind_some, ← jumpBranch_some hv, hb, h2]; rfl
  have h5 : treeStates c w.1 (v ++ [n]) = some (childLaunch st ch (w.1.2.2 (v ++ [n]))) := by
    rw [states_snoc, hst, Option.bind_some, h3]; rfl
  exact ⟨n, ch, h2, h3, h4, h5, by rw [jumpBranch_some h4]; simp only [treeBranch, h5]⟩

/-- Every present node has a list of labels. -/
theorem all_labels (hw : Alg s c w) (v : Node) : ∀ st, treeStates c w.1 v = some st →
    ∃ a, w ∈ Lb c a ∧ jumpNode c w a = some v := by
  induction v using List.reverseRecOn with
  | nil => exact fun _ _ => ⟨[], by rw [Lb_nil]; trivial, rfl⟩
  | append_singleton v j ih =>
    intro st' h
    rw [states_snoc] at h
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ch, h3, -⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨a, ha, hv⟩ := ih st h1
    obtain ⟨hb, hs⟩ := node_snoc hw ha hv h1
    have hM := (hw a ha).2.2
    rw [hb] at hM
    obtain ⟨k, hk, hc⟩ := child_label hM h3
    have hk' : lj k (pth c a w) ≠ 0 := by unfold pth; rw [hb]; exact hk
    obtain ⟨n, ch', c1, -, c3, -⟩ := hs k hk'
    have : n = j := Option.some.inj (c1.symm.trans hc)
    subst this
    exact ⟨a ++ [k], by rw [Lb_snoc]; exact ⟨hk', ha⟩, c3⟩

end CriticalFK.P158
