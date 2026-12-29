import CriticalFK.P614Assembly
import CriticalFK.P614Lines
import CriticalFK.P614Transport
import CriticalFK.P614Whole
import CriticalFK.P38NullTransfer
import CriticalFK.P38S43Readout
import CriticalFK.P201Loops
import CriticalFK.S49Statements1

/-! Remaining, independent obligations for the strengthened loop theorem.
The difficult first-layer argument is separated into a stochastic estimate
at chart contacts and a geometric assembly on the actual P25 tree.
The other two obligations concern change of law and measurable resampling.
None of the definitions below asserts a new theorem about an SLE law. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint

namespace CriticalFK.P614

/-- The physical trace of a splitting line, rather than its trace in its
own half-plane chart. These two traces must not be confused at contacts. -/
def treeLine (ω : P25.Om) (ν : P25.Nd) : Set ℂ :=
  pt ⁻¹' ((P25.T0 P25.p4).ch ν ω '' (ω ν).trace)

/-- Points of that line coming from the boundary of its source chart. -/
def treeContacts (ω : P25.Om) (ν : P25.Nd) : Set ℂ :=
  H ∩ pt ⁻¹' ((P25.T0 P25.p4).ch ν ω '' ((ω ν).trace \ half))

/-- Only the counting estimate at contacts is requested here. The open
chart estimate is already supplied by `ae_tree_mild` and `Count.image`.
Exceptional joining points may depend on the splitting vertex. -/
def ContactCounts (ω : P25.Om) : Prop :=
  ∀ ν ∈ P25.Typed.Nf P25.p4 (P25.ty0 P25.p4),
    ω ∈ (P25.T0 P25.p4).ex ν →
    ∃ e : Set ℂ, e.Countable ∧ ∀ x ∈ treeContacts ω ν \ e,
      ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ U ⊆ H ∧
        P302.Count U (treeLine ω ν)

/-- Regularity of the terminal cell boundaries of the independent tree. -/
def TreeCellsRegular (ω : P25.Om) : Prop :=
  ∀ ν, (P25.T0 P25.p4).bd (P25.Typed.Nf P25.p4 (P25.ty0 P25.p4)) ω ν →
    Regular (pt ⁻¹' frontier ((P25.T0 P25.p4).cs ν ω))

/-- The event used in conditional resampling. -/
def FreshRegular (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  ∀ n, S10.CellIndex U (P38.rootLayer U c h) n →
    JordanDisk (onSphere (S10.cell U (P38.rootLayer U c h) n)) ∧
    Regular (pt ⁻¹' frontier (onSphere (S10.cell U (P38.rootLayer U c h) n)))

/-- Stochastic part at contacts: localize the ambient level line before
the adjacent force collision and compare its stopped driving evolution.
Use `P302.ae_cnt_evolution` (P302VarEvo.lean), the two-level-line coupling
in IGBlueprint/Lib/ExtWangWuLevelTwo.lean, and P25JoSec/P25JoRec.lean.
The estimate is in the original half-plane, including source-boundary hits;
`P614.ae_tree_mild` alone does not prove it. -/
def Gap1 : Prop := ∀ᵐ ω ∂(P25.T0 P25.p4).P, ContactCounts ω

/-- Geometric part, independently assuming the contact estimate: induct
over the finite ancestry to prove area zero, combine contact counts with
`P302.Count.image`, and identify the two boundary arcs of each final cell.
Use P25JoSec.lean, P25JoFin.lean (`no_touch`, `jd_cell`), P614Arc.lean,
P614Local.lean (`mild_congr`, `Regular.union`), and `ae_tree_mild`. -/
def Gap2 : Prop :=
  (∀ᵐ ω ∂(P25.T0 P25.p4).P, ContactCounts ω) →
    ∀ᵐ ω ∂(P25.T0 P25.p4).P, TreeCellsRegular ω

/-- Change of law, independently assuming regular terminal tree cells.
Use `P25.Gt.ae_eq`, `Gt.law_eq` (P25JoTr.lean), `layer_cell`, and
`P25.no_touch`/`jordan` (P25JoFin.lean); transport compact boundaries by
`P614.Regular.image_compact` and factor through the measurable field map.
Treat arbitrary bounded disks and constant boundary heights; do not assume
Borel measurability of Regular. -/
def Gap3 : Prop :=
  (∀ᵐ ω ∂(P25.T0 P25.p4).P, TreeCellsRegular ω) →
    ∀ U : Window, P25.BoundedDisk U → ∀ c : ℝ,
      ∀ᵐ h ∂gffLaw U (fun _ => c), FreshRegular U c h

/-- Descriptive measurability, independent of all stochastic estimates.
Code Jordan boundaries by simple loops; use rational interval counts as
in P302VarMeas.lean (`measurable_tc`, `tc_of_cnt`, `cnt_of_tc`), allowing
rational exponents in (1,2). Code countability of the closed bad-point set
by the coanalytic countable-compact-set criterion, then use the measurable
root layer/cell maps in P38SubtreeLaw/P202. -/
def Gap4 : Prop := P38.NullLocalProperty FreshRegular

/-- Conditional resampling propagates fresh-layer regularity through every
active node. This part needs no new measurable selection of good loops. -/
theorem ae_nested_regular_of_fresh
    (hfresh : ∀ U : Window, P25.BoundedDisk U → ∀ c : ℝ,
      ∀ᵐ h ∂gffLaw U (fun _ => c), FreshRegular U c h)
    (hlocal : P38.NullLocalProperty FreshRegular)
    {D : Set Sph} {μ : ProbabilityMeasure ST3.LoopCollection}
    (hμ : S43.IsNestedCLE4In D μ) :
    ∀ᵐ Γ ∂(μ : Measure ST3.LoopCollection), ∀ i : ST3.Occurrence Γ,
      Regular (pt ⁻¹' (ST3.occurrenceLoop i).trace) := by
  obtain ⟨U, hU, _, F, hF, he, hread⟩ := hμ
  let : IsProbabilityMeasure (gffLaw U (fun _ => 0)) := P201.gff_prob hU.2 0
  have hall := P38.ae_all_node_properties_null P201.U6_1a_new.1 hlocal hfresh hU 0
  have hr : ∀ᵐ h ∂gffLaw U (fun _ => 0), ∀ i : ST3.Occurrence (F h),
      Regular (pt ⁻¹' (ST3.occurrenceLoop i).trace) := by
    filter_upwards [hall, hread] with h hh hr
    apply (nestedReadout_regular_iff hr.1).2
    rintro ⟨s, hne, ha⟩
    cases s with
    | nil => exact (hne rfl).elim
    | cons n s =>
      have ha' : P38.ActiveNode U 0 h (n :: s) :=
        (P38.s43_activeNode U 0 h (n :: s)).1 ha
      have hp := (hh s ha'.1 n ha'.2).2
      simpa only [S49.flat, P38.s43_nodeState, P38.nodeState,
        P38.nodeLayer, P38.rootLayer] using hp
  rw [← he]
  exact ae_regular_map hF hr

/-- Assembly for the exact repaired S49 statement. The three S43 inputs
are the earlier whole-plane steps, already used by P614Whole. -/
theorem LoopsRemovable_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4)
    (hn : S49.LoopNames) (hc : S43.WholePlaneLocalCoupling)
    (hm : S43.WholePlaneMobius) (hs : S43.WholePlane) :
    CriticalFK.S49.LoopsRemovable := by
  have hf := h3 (h2 h1)
  apply loopsRemovable_iff.2
  refine ⟨ae_nested_regular_of_fresh hf h4 hn.1, ?_⟩
  exact ae_regular_whole_of_disks hc hm hs hn.2.1
    (fun _ _ _ hμ => ae_nested_regular_of_fresh hf h4 hμ)

#print axioms ae_nested_regular_of_fresh
#print axioms LoopsRemovable_plan

end CriticalFK.P614
