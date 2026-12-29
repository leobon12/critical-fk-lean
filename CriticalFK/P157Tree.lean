import CriticalFK.P157Repair
import CriticalFK.P103Run

/-! P157: the recursion one step at a time, for one sample. Deterministic. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P157
open S07

abbrev Smp := RecursiveInput × ST3.LoopCollection

variable {c : ℝ} {w : Smp}

lemma descend_append (U : Node → ℝ) (j : ℕ) (r : Node) : ∀ (v : Node) (o : Option LaunchState),
    descend U v o (r ++ [j]) = (descend U v o r).bind fun st =>
      (st.branch.exploration.offspring j).map fun ch => childLaunch st ch (U (v ++ r ++ [j])) := by
  induction r with
  | nil =>
    intro v o
    cases o with
    | none => simp [descend]
    | some st => cases h : st.branch.exploration.offspring j <;> simp [descend, h]
  | cons i r ih =>
    intro v o
    cases o with
    | none => simp [descend]
    | some st =>
      cases h : st.branch.exploration.offspring i with
      | none => simp [descend, h]
      | some ch => simp only [List.cons_append, descend, h]; rw [ih]; simp

/-- The state of the root. -/
lemma states_nil : treeStates c w.1 [] =
    some (initialLaunch (freshMarked w.1.1 (w.1.2.2 [])) c w.1.2.1) := rfl

/-- The state of a child. -/
lemma states_snoc {v : Node} {j : ℕ} {st' : LaunchState} :
    treeStates c w.1 (v ++ [j]) = some st' ↔ ∃ st ch, treeStates c w.1 v = some st ∧
      st.branch.exploration.offspring j = some ch ∧
      st' = childLaunch st ch (w.1.2.2 (v ++ [j])) := by
  unfold treeStates recursiveStates
  rw [descend_append]
  simp only [List.nil_append, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨st, h1, ch, h2, h3⟩; exact ⟨st, ch, h1, h2, h3.symm⟩
  · rintro ⟨st, ch, h1, h2, h3⟩; exact ⟨st, h1, ch, h2, h3.symm⟩

/-- The branch of a node is the readout of its sample. -/
lemma branch_sample {v : Node} {st : LaunchState} (h : treeStates c w.1 v = some st) :
    st.branch = cutReadout 2 (nodeSample st) := by
  rcases List.eq_nil_or_concat v with rfl | ⟨r, j, rfl⟩
  · rw [states_nil] at h; rw [← Option.some.inj h]; rfl
  · rw [List.concat_eq_append] at h
    obtain ⟨st₀, ch, -, -, rfl⟩ := states_snoc.1 h; rfl

/-- The chart of a cut disk is the chart of a component. -/
lemma child_spec {st : LaunchState} {v : Node} (h : treeStates c w.1 v = some st) {j : ℕ} {ch : S05.PinchDisk S05.D}
    (hj : st.branch.exploration.offspring j = some ch) :
    ∃ s U, IGBlueprint.IsComp (S05.complementAt (nodeSample st).1 (nodeSample st).2 s) U ∧ ch.chart = S05.componentChart U := by
  rw [branch_sample h] at hj
  exact P103.offspring_spec hj

lemma chart_ball (U : Set ℂ) (hU : U ⊆ IGBlueprint.D) : S05.componentChart U '' IGBlueprint.D ⊆ IGBlueprint.D := by
  have h0 : (0 : ℂ) ∈ IGBlueprint.D := by simp [IGBlueprint.D]
  unfold S05.componentChart
  split_ifs with h
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ < 1 := by simpa [IGBlueprint.D] using hz
    simp only [S05.radialExtension, ite_eq_left hz']
    exact hU (h.choose_spec.1.2.mapsTo hz)
  · rintro _ ⟨z, -, rfl⟩; exact h0

lemma child_sub {st : LaunchState} {v : Node} (h : treeStates c w.1 v = some st) {j : ℕ} {ch : S05.PinchDisk S05.D}
    (hj : st.branch.exploration.offspring j = some ch) : ch.chart '' IGBlueprint.D ⊆ IGBlueprint.D := by
  obtain ⟨s, U, ⟨z, -, hU⟩, e⟩ := child_spec h hj
  rw [e]
  refine chart_ball U ?_
  rw [hU]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

lemma domain_some {v : Node} {st : LaunchState} (h : treeStates c w.1 v = some st) :
    (recursiveTiling c w).domain v = st.intoAncestor '' IGBlueprint.D := by
  change recursiveDomain (treeStates c w.1) v = _
  simp only [recursiveDomain, h]

lemma present_iff {v : Node} : (recursiveTiling c w).present v = true ↔ ∃ st, treeStates c w.1 v = some st :=
  Option.isSome_iff_exists

/-- First clause of `ShrinkingTiling`, for every sample. -/
theorem nested (v : Node) (j : ℕ) (h : (recursiveTiling c w).present (v ++ [j]) = true) :
    (recursiveTiling c w).present v = true ∧
      (recursiveTiling c w).domain (v ++ [j]) ⊆ (recursiveTiling c w).domain v := by
  obtain ⟨st', h'⟩ := present_iff.1 h
  obtain ⟨st, ch, h1, h2, rfl⟩ := states_snoc.1 h'
  refine ⟨present_iff.2 ⟨st, h1⟩, ?_⟩
  rw [domain_some h1, domain_some h']
  change (st.intoAncestor ∘ ch.chart) '' _ ⊆ _
  rw [image_comp]
  exact image_mono (child_sub h1 h2)

lemma positive_snoc {v : Node} {j : ℕ} {st : LaunchState} {ch : S05.PinchDisk S05.D} (h : treeStates c w.1 v = some st)
    (hj : st.branch.exploration.offspring j = some ch) :
    (recursiveTiling c w).positive (v ++ [j]) = ch.positive := by
  change positiveNode (treeStates c w.1) (v ++ [j]) = _
  simp [positiveNode, h, hj]

end CriticalFK.P157
