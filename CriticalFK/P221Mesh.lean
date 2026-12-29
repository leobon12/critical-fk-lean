import CriticalFK.S10StatementsEnergy

/-! The finite macroscopic hierarchy consequence of L6.8, used on p. 101.
This is a statement about one hierarchy; a countable union of such finite
sets is not asserted to be finite. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

theorem cell_subset (U : Window) (A : Layer) (i : ℕ) :
    points (cell U A i) ⊆ points U := by
  intro z hz
  have hz' : z ∈ (if CellIndex U A i then rawCell U A i else ∅) :=
    interior_subset hz
  split_ifs at hz' with hi
  · exact (connectedComponentIn_subset _ _ hz').1
  · exact False.elim hz'

theorem sweepNode_child (U : Window) (c : ℝ) (h : Fld U) (a : List ℕ) (i : ℕ) :
    sweepNode U c h (a ++ [i]) = nextHalf c (sweepNode U c h a) i := by
  simp [sweepNode, List.foldl_append]

theorem sweepNode_child_subset (U : Window) (c : ℝ) (h : Fld U)
    (a : List ℕ) (i : ℕ) :
    points (sweepNode U c h (a ++ [i])).domain ⊆
      points (sweepNode U c h a).domain := by
  rw [sweepNode_child]
  exact cell_subset _ _ _

theorem sweepNode_domain_subset (U : Window) (c : ℝ) (h : Fld U) (a : List ℕ) :
    points (sweepNode U c h a).domain ⊆ points U := by
  induction a using List.reverseRecOn with
  | nil => exact Subset.rfl
  | append_singleton a i ih => exact (sweepNode_child_subset U c h a i).trans ih

theorem present_child_active (U : Window) (c : ℝ) (h : Fld U)
    (a : List ℕ) (i : ℕ)
    (hp : (sweepNode U c h (a ++ [i])).present = true) :
    (sweepNode U c h a).present = true ∧ (sweepNode U c h a).active = true := by
  rw [sweepNode_child] at hp
  have hh : (sweepNode U c h a).present = true ∧
      (sweepNode U c h a).active = true ∧
      CellIndex (sweepNode U c h a).domain
        (halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
          (sweepNode U c h a).field) i := of_decide_eq_true hp
  exact ⟨hh.1, hh.2.1⟩

/-- Stage finiteness plus a uniform active mesh controls terminal cells too:
every present nonroot node has an active parent containing it. -/
theorem finite_large_present (U : Window) (c : ℝ) (h : Fld U)
    (hU : Bornology.IsBounded (points U)) (hm : UniformActiveMesh U c h)
    (hf : StageNullFamily U c h) {ε : ℝ} (hε : 0 < ε) :
    {a : List ℕ | (sweepNode U c h a).present = true ∧
      ε ≤ Metric.diam (closure (points (sweepNode U c h a).domain))}.Finite := by
  obtain ⟨N, hN⟩ := hm ε hε
  have bound : ∀ a : List ℕ, (sweepNode U c h a).present = true →
      ε ≤ Metric.diam (closure (points (sweepNode U c h a).domain)) →
      a.length ≤ N := by
    intro a hp hd
    induction a using List.reverseRecOn with
    | nil => simp
    | append_singleton a i ih =>
      have ha := present_child_active U c h a i hp
      have hdiam : Metric.diam (closure (points (sweepNode U c h (a ++ [i])).domain)) ≤
          Metric.diam (closure (points (sweepNode U c h a).domain)) :=
        Metric.diam_mono (closure_mono (sweepNode_child_subset U c h a i))
          (hU.subset (sweepNode_domain_subset U c h a)).closure
      have hn : a.length < N := by
        by_contra hn
        exact (not_lt_of_ge (hd.trans hdiam))
          (hN a.length (Nat.le_of_not_gt hn) a rfl ha.1 ha.2)
      simpa using Nat.succ_le_of_lt hn
  have H : (⋃ n ∈ Finset.range (N + 1),
      {a : List ℕ | a.length = n ∧ (sweepNode U c h a).present = true ∧
        ε ≤ Metric.diam (closure (points (sweepNode U c h a).domain))}).Finite :=
    (Finset.range (N + 1)).finite_toSet.biUnion fun n _ => hf n ε hε
  apply H.subset
  intro a ha
  exact mem_iUnion₂.mpr ⟨a.length, Finset.mem_range.mpr
    (Nat.lt_succ_of_le (bound a ha.1 ha.2)), rfl, ha.1, ha.2⟩

/-- Uses exactly `L6_8.2.2`: uniform active mesh and stage null-family.
The child-reachability clause and the two numerical estimates are unused. -/
theorem finite_large_present_of (hmesh : S10.L6_8) :
    ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
      ∀ μ : Measure (Fld U), μ ≪ gffLaw U (fun _ => c * heightGap) →
        ∀ᵐ h ∂μ, ∀ ε : ℝ, 0 < ε →
          {a : List ℕ | (sweepNode U c h a).present = true ∧
            ε ≤ Metric.diam (closure (points (sweepNode U c h a).domain))}.Finite := by
  intro U hU c μ hμ
  filter_upwards [hmesh.2.2 U hU c μ hμ] with h hh
  exact fun _ hε => finite_large_present U c h hU.2 hh.1 hh.2.1 hε

end CriticalFK.P221
