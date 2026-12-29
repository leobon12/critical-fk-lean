import CriticalFK.P157Ray
import CriticalFK.P140Loops

/-! P157: every loop of the ensemble is found (p. 66), for one sample. Deterministic. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P157
open S07 S05 S04

variable {c : ℝ} {w : Smp}

/-- The clause `LoopsSurvive` at one sample. -/
def Survive (c : ℝ) (w : Smp) : Prop :=
  ∀ v st, treeStates c w.1 v = some st → ∀ i : ST3.Occurrence w.2,
    (ST3.occurrenceLoop i).trace ⊆ OnePoint.some '' (st.intoAncestor '' IGBlueprint.D) →
    ∃ j ch, st.branch.exploration.offspring j = some ch ∧
      ((ch.positive = true ∧
          OnePoint.some '' (st.intoAncestor '' (ch.image '' Icc 0 ch.perimeter)) =
            (ST3.occurrenceLoop i).trace) ∨
        (ST3.occurrenceLoop i).trace ⊆
          OnePoint.some '' ((st.intoAncestor ∘ ch.chart) '' IGBlueprint.D))

def Inside (Γ : ST3.LoopCollection) : Prop :=
  ∀ i : ST3.Occurrence Γ, (ST3.occurrenceLoop i).trace ⊆ ST3.disk 1

lemma child_state {v : Node} {st : LaunchState} (h : treeStates c w.1 v = some st) {j : ℕ} {ch : PinchDisk S05.D}
    (hj : st.branch.exploration.offspring j = some ch) :
    treeStates c w.1 (v ++ [j]) = some (childLaunch st ch (w.1.2.2 (v ++ [j]))) :=
  states_snoc.2 ⟨st, ch, h, hj, rfl⟩

theorem found (h : Sound c w) (hs : Survive c w) (hi : Inside w.2) (i : ST3.Occurrence w.2)
    (hd : 0 < ediam (OnePoint.some ⁻¹' (ST3.occurrenceLoop i).trace)) :
    ∃ v, Pre c w v ∧ Pos c w v = true ∧ frontier (Dom c w v) = OnePoint.some ⁻¹' (ST3.occurrenceLoop i).trace := by
  by_contra hcon
  push Not at hcon
  have key : ∀ n : ℕ, ∃ v : Node, v.length = n ∧ Pre c w v ∧
      (ST3.occurrenceLoop i).trace ⊆ OnePoint.some '' Dom c w v := by
    intro n
    induction n with
    | zero =>
      refine ⟨[], rfl, present_iff.2 ⟨_, states_nil⟩, (hi i).trans ?_⟩
      change _ ⊆ OnePoint.some '' (recursiveTiling c w).domain []
      rw [domain_some states_nil]
      change _ ⊆ OnePoint.some '' (id '' ball 0 1)
      rw [image_id]; exact Subset.rfl
    | succ n ih =>
      obtain ⟨v, hv, hp, ht⟩ := ih
      obtain ⟨st, hst⟩ := present_iff.1 hp
      change _ ⊆ OnePoint.some '' (recursiveTiling c w).domain v at ht
      rw [domain_some hst] at ht
      obtain ⟨j, ch, hj, h1⟩ := hs v st hst i ht
      have h' := child_state hst hj
      have hp' : Pre c w (v ++ [j]) := present_iff.2 ⟨_, h'⟩
      rcases h1 with ⟨h1, h2⟩ | h1
      · refine absurd ?_ (hcon _ hp' ((positive_snoc hst hj).trans h1))
        rw [image_circle hst hj (h.ok _ _ h')] at h2
        change frontier ((recursiveTiling c w).domain _) = _
        rw [domain_some h']
        change frontier ((childLaunch st ch (w.1.2.2 (v ++ [j]))).intoAncestor '' ball 0 1) = _
        rw [nc_frontier (into_ok h.ok _ _ h').1, ← h2, preimage_image_eq _ OnePoint.coe_injective]
        change (st.intoAncestor ∘ ch.chart) '' sphere 0 1 = _
        rw [image_comp]
      · refine ⟨v ++ [j], by simp [hv], hp', ?_⟩
        change _ ⊆ OnePoint.some '' (recursiveTiling c w).domain _
        rw [domain_some h']; exact h1
  have hm := mesh_null h
  have hle : ∀ n, ediam (OnePoint.some ⁻¹' (ST3.occurrenceLoop i).trace) ≤ generationMesh (recursiveTiling c w) n := by
    intro n
    obtain ⟨v, hv, hp, ht⟩ := key n
    refine le_trans ?_ (le_iSup (fun v : {v : Node // v.length = n} =>
      if (recursiveTiling c w).present v.val = true then ediam (closure ((recursiveTiling c w).domain v.val)) else 0) ⟨v, hv⟩)
    dsimp only
    rw [ite_eq_left hp]
    refine ediam_mono ((preimage_mono ht).trans ?_)
    rw [preimage_image_eq _ OnePoint.coe_injective]; exact subset_closure
  exact absurd hd (not_lt.2 (ge_of_tendsto' hm hle))

/-- **All clauses at one sample.** -/
theorem shrinking (h : Sound c w) (hs : Survive c w) (hi : Inside w.2) : ShrinkingTiling (recursiveTiling c w) := by
  refine ⟨fun v j hv => ⟨(nested v j hv).1, closure_mono (nested v j hv).2⟩, fun ε hε => ?_, mesh_null h,
    fun v _ => ⟨_, le_rfl⟩, fun n hn => ?_⟩
  · refine (finite_large h ε hε).subset ?_
    rintro v ⟨hv, h1⟩
    change _ ≤ ediam (Cl c w v)
    rw [Cl, ite_eq_left hv]; exact h1
  · change 0 < ediam (loopAt w.2 n) at hn
    change ∃ v, _ ∧ _ ∧ _ = loopAt w.2 n
    unfold loopAt at hn ⊢
    cases hp : loopEnumerator w.2 n with
    | none => rw [hp] at hn; simp at hn
    | some p =>
      rw [hp] at hn
      have hocc : p.2 < w.2.multiplicity p.1 := ((P140.LoopEnumeration_exists_of.2 w.2).1 p).2 ⟨n, hp⟩
      exact found h hs hi ⟨p, hocc⟩ hn

end CriticalFK.P157
