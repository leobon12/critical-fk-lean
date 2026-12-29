import CriticalFK.S10DefsSweep

/-! Deterministic checks on the actual stopped sweep, including its junk values.
No local-set or probabilistic assumption is used in this file. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

theorem cell_subset (U : Window) (A : Layer) (i : ℕ) :
    points (cell U A i) ⊆ points U \ A.trace := by
  unfold cell points win
  split_ifs with hi
  · exact interior_subset.trans (connectedComponentIn_subset _ _)
  · simp

theorem nextHalf_domain_subset (c : ℝ) (N : HalfNode) (i : ℕ) :
    points (nextHalf c N i).domain ⊆ points N.domain :=
  (cell_subset _ _ _).trans sdiff_subset

theorem nextHalf_present_parent (c : ℝ) (N : HalfNode) (i : ℕ)
    (hi : (nextHalf c N i).present = true) :
    N.present = true ∧ N.active = true := by
  have ht : N.present = true ∧ N.active = true ∧
      CellIndex N.domain (halfLayer N.domain N.mean N.field) i := of_decide_eq_true hi
  exact ⟨ht.1, ht.2.1⟩

theorem sweepNode_append (U : Window) (c : ℝ) (h : Fld U) (a b : List ℕ) :
    sweepNode U c h (a ++ b) = b.foldl (nextHalf c) (sweepNode U c h a) := by
  simp only [sweepNode, List.foldl_append]

theorem sweepNode_append_singleton (U : Window) (c : ℝ) (h : Fld U)
    (a : List ℕ) (i : ℕ) :
    sweepNode U c h (a ++ [i]) = nextHalf c (sweepNode U c h a) i := by
  simp only [sweepNode_append, List.foldl_cons, List.foldl_nil]

theorem sweepNode_domain_subset (U : Window) (c : ℝ) (h : Fld U) (a b : List ℕ) :
    points (sweepNode U c h (a ++ b)).domain ⊆ points (sweepNode U c h a).domain := by
  induction b using List.reverseRecOn with
  | nil => simp
  | append_singleton b i ih =>
      rw [← List.append_assoc, sweepNode_append_singleton]
      exact (nextHalf_domain_subset _ _ _).trans ih

theorem sweepNode_domain_subset_root (U : Window) (c : ℝ) (h : Fld U) (a : List ℕ) :
    points (sweepNode U c h a).domain ⊆ points U := by
  simpa only [List.nil_append, sweepNode, List.foldl_nil, rootNode] using
    sweepNode_domain_subset U c h [] a

theorem mem_activeAreaSet_iff (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) (z : ℂ) :
    z ∈ activeAreaSet U c h n ↔ ∃ a : List ℕ, a.length = n ∧
      (sweepNode U c h a).present = true ∧ (sweepNode U c h a).active = true ∧
      z ∈ points (sweepNode U c h a).domain := by
  simp only [activeAreaSet, mem_iUnion]
  tauto

theorem activeAreaSet_zero (U : Window) (c : ℝ) (h : Fld U) :
    activeAreaSet U c h 0 = points U := by
  ext z
  simp [mem_activeAreaSet_iff, sweepNode, rootNode]

theorem activeAreaSet_succ_subset (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) :
    activeAreaSet U c h (n + 1) ⊆ activeAreaSet U c h n := by
  intro z hz
  obtain ⟨a, ha, hp, _, hz⟩ := (mem_activeAreaSet_iff _ _ _ _ _).mp hz
  cases a using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton a i =>
      rw [sweepNode_append_singleton] at hp hz
      obtain ⟨hpp, hpa⟩ := nextHalf_present_parent c _ i hp
      refine (mem_activeAreaSet_iff _ _ _ _ _).mpr ⟨a, ?_, hpp, hpa, ?_⟩
      · simpa only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] using ha
      · exact nextHalf_domain_subset c _ i hz

theorem activeAreaSet_antitone (U : Window) (c : ℝ) (h : Fld U) :
    Antitone (activeAreaSet U c h) :=
  antitone_nat_of_succ_le (activeAreaSet_succ_subset U c h)

theorem activeAreaSet_subset (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) :
    activeAreaSet U c h n ⊆ points U := by
  rw [← activeAreaSet_zero U c h]
  exact activeAreaSet_antitone U c h (Nat.zero_le n)

theorem activeAreaSet_isOpen (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) :
    IsOpen (activeAreaSet U c h n) := by
  unfold activeAreaSet
  exact isOpen_iUnion fun a => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    (sweepNode U c h a).domain.isOpen

theorem stageNullFamily_zero (U : Window) (c : ℝ) (h : Fld U) (ε : ℝ) :
    {a : List ℕ | a.length = 0 ∧ (sweepNode U c h a).present = true ∧
      ε ≤ Metric.diam (closure (points (sweepNode U c h a).domain))}.Finite := by
  apply (finite_singleton ([] : List ℕ)).subset
  intro a ha
  simpa using List.length_eq_zero_iff.mp ha.1

end CriticalFK.P214
