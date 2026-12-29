import CriticalFK.S10DefsChangeDomain
import Mathlib.Topology.Constructions

/-! The proposed extra outer buffer and its geometric consequences.
These lemmas do not assert Gaussian equivalence. -/

noncomputable section
open Set Filter Topology IGBlueprint

namespace CriticalFK.P207
open S10

/-- A geometric enlargement of the region on which the two domains agree.
It puts the entire observed collar strictly inside the agreement region. -/
def ChangeExtension (r : PairRecord) (d : ProtectedChange) (A : Window) : Prop :=
  IsCompact (closure (points A)) ∧
  closure (points (d.buffer 4)) ⊆ points A ∧
  d.target ∉ closure (onSphere A) ∧
  points d.targetDomain ∩ points A = points (oldDomain r d) ∩ points A ∧
  (∀ z ∈ frontier (points (oldDomain r d)) ∩ points A,
    pt z ≠ r.2.1.arc.start → pt z ≠ r.2.1.arc.finish →
    Tendsto (fun w => pairHarmonic r d.side w - changedMean r d w)
      (𝓝[points (oldDomain r d)] z) (𝓝 0)) ∧
  ∀ x ∈ d.word.marks, d.chart (realPt x) ∈ onSphere A →
    d.chart (realPt x) = r.2.1.arc.start ∨ d.chart (realPt x) = r.2.1.arc.finish

/-- The enlargement is now included in the repaired `ValidChange`. -/
def BufferedChange (r : PairRecord) (d : ProtectedChange) : Prop :=
  ValidChange r d ∧ ∃ A : Window, ChangeExtension r d A

theorem bufferedChange_iff_validChange {r : PairRecord} {d : ProtectedChange} :
    BufferedChange r d ↔ ValidChange r d := by
  refine ⟨And.left, fun hd => ⟨hd, ?_⟩⟩
  exact hd.2.2.2.2.2.2.2.2.2

theorem comparison_subset_last_buffer {r : PairRecord} {d : ProtectedChange}
    (hd : ValidChange r d) :
    points (comparisonWindow r d) ⊆ points (d.buffer 4) := by
  have hstep (i : Fin 4) : points (d.buffer i.castSucc) ⊆ points (d.buffer i.succ) :=
    subset_closure.trans (hd.2.2.2.2.1 i)
  have h24 : points (d.buffer 2) ⊆ points (d.buffer 4) :=
    (hstep 2).trans (hstep 3)
  have h04 : points (d.buffer 0) ⊆ points (d.buffer 4) :=
    (hstep 0).trans ((hstep 1).trans h24)
  intro z hz
  change z ∈ (points (oldDomain r d) ∩ points (d.buffer 0)) ∪
    points (innerCollar r d) ∪ points (outerCollar r d) at hz
  rcases hz with (hz | hz) | hz
  · exact h04 hz.2
  · exact h24 (interior_subset hz).2.1
  · exact (interior_subset hz).2.1

/-- Agreement on an open neighborhood also identifies the frontiers there. -/
theorem frontiers_eq_on_open {D T A : Set ℂ} (hA : IsOpen A)
    (h : T ∩ A = D ∩ A) : frontier T ∩ A = frontier D ∩ A := by
  rw [← frontier_inter_open_inter hA, h, frontier_inter_open_inter hA]

/-- A test of the domain-agreement subclause alone: agreement on an open
observation window does not imply agreement at its observation edge.
This is not a counterexample to the full `ValidChange` predicate. -/
theorem open_agreement_without_boundary_margin :
    ∃ D T A : Window, IsCompact (closure (points A)) ∧
      points T ∩ points A = points D ∩ points A ∧
      ∃ z ∈ closure (points A), z ∈ frontier (points T) ∧
        z ∉ frontier (points D) := by
  let A : Window := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
  refine ⟨⊤, A, A, ?_, ?_, 1, ?_, ?_, ?_⟩
  · change IsCompact (closure (Metric.ball (0 : ℂ) 1))
    rw [closure_ball _ (by norm_num)]
    exact isCompact_closedBall _ _
  · change Metric.ball (0 : ℂ) 1 ∩ Metric.ball 0 1 = Set.univ ∩ Metric.ball 0 1
    simp
  · change (1 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1)
    rw [closure_ball _ (by norm_num)]
    simp
  · change (1 : ℂ) ∈ frontier (Metric.ball (0 : ℂ) 1)
    rw [frontier_ball _ (by norm_num)]
    simp
  · change (1 : ℂ) ∉ frontier Set.univ
    simp

/-- No new artificial domain boundary can occur on the closed observation
window under the added geometric margin. -/
theorem buffered_comparison_geometry {r : PairRecord} {d : ProtectedChange}
    (hd : BufferedChange r d) :
    ∃ A : Window, ChangeExtension r d A ∧
      closure (points (comparisonWindow r d)) ⊆ points A ∧
      frontier (points d.targetDomain) ∩ closure (points (comparisonWindow r d)) =
        frontier (points (oldDomain r d)) ∩ closure (points (comparisonWindow r d)) := by
  obtain ⟨A, hA⟩ := hd.2
  have hsub := (closure_mono (comparison_subset_last_buffer hd.1)).trans hA.2.1
  refine ⟨A, hA, hsub, ?_⟩
  have hf := frontiers_eq_on_open A.isOpen hA.2.2.2.1
  ext z
  constructor
  · rintro ⟨hz, hc⟩
    exact ⟨(show z ∈ frontier (points (oldDomain r d)) ∩ points A from
      hf ▸ ⟨hz, hsub hc⟩).1, hc⟩
  · rintro ⟨hz, hc⟩
    exact ⟨(show z ∈ frontier (points d.targetDomain) ∩ points A from
      hf.symm ▸ ⟨hz, hsub hc⟩).1, hc⟩

end CriticalFK.P207
