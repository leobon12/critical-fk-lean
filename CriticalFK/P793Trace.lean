import CriticalFK.P38NodeDomains
import CriticalFK.P38S43Readout
import CriticalFK.P38WindowBoundary
import CriticalFK.P201Loops
import CriticalFK.P170Loops
import CriticalFK.S49DefsCut

/-! P793, part 1: the loops of the nested CLE4 have Lebesgue-null traces, in disks
(two-valued sets have volume 0). The whole plane is in `P793Whole`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P793
open S10 ST3 S49

/-- A component of an open set has its frontier outside of the open set. -/
theorem frontier_rawCell (U : Window) (A : Layer) (n : ℕ) :
    frontier (rawCell U A n) ⊆ closure (points U) \ (points U \ A.trace) := by
  have ho : IsOpen (points U \ A.trace) := U.isOpen.sdiff A.closed.isClosed
  intro z hz
  refine ⟨closure_mono ((connectedComponentIn_subset _ _).trans sdiff_subset)
    (frontier_subset_closure hz), fun hO => ?_⟩
  have hc : IsOpen (connectedComponentIn (points U \ A.trace) z) := ho.connectedComponentIn
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 (frontier_subset_closure hz) _ hc
    (mem_connectedComponentIn hO)
  have he : connectedComponentIn (points U \ A.trace) z = rawCell U A n :=
    (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hw').symm
  have hi : z ∈ rawCell U A n := he ▸ mem_connectedComponentIn hO
  have hop : IsOpen (rawCell U A n) := ho.connectedComponentIn
  exact (hop.frontier_eq ▸ hz).2 hi

/-- One generation: the frontier of a cell is null, when the frontier of the domain is. -/
theorem frontier_cell_null {U : Window} {A : Layer} (hA : P201.Reg U A)
    (hU : volume (frontier (points U)) = 0) {n : ℕ} (hn : CellIndex U A n) :
    volume (frontier (points (cell U A n))) = 0 := by
  have ho : IsOpen (rawCell U A n) :=
    (U.isOpen.sdiff A.closed.isClosed).connectedComponentIn
  have he : points (cell U A n) = rawCell U A n := by
    rw [cell, ite_eq_left hn]
    exact ho.interior_eq
  rw [he]
  refine measure_mono_null (fun z hz => ?_) (measure_union_null hA.2.2.1 hU)
  have h := frontier_rawCell U A n hz
  by_cases hzU : z ∈ points U
  · exact Or.inl ⟨by_contra fun ht => h.2 ⟨hzU, ht⟩, hzU⟩
  · exact Or.inr (U.isOpen.frontier_eq ▸ ⟨h.1, hzU⟩)

theorem node_frontier_null {U : Window} (hU : volume (frontier (points U)) = 0)
    {c : ℝ} {k : Fld U}
    (hk : ∀ s, P38.ActiveNode U c k s →
      P38.RootRegular (P38.nodeState U c k s).1 (P38.nodeState U c k s).2
        (restrictField (P38.nodeState U c k s).1 k)) :
    ∀ s, P38.ActiveNode U c k s →
      volume (frontier (points (P38.nodeState U c k s).1)) = 0 := by
  intro s
  induction s with
  | nil => exact fun _ => hU
  | cons i s ih => exact fun hs => frontier_cell_null (hk s hs.1) (ih hs.1) hs.2

/-- The loops which are contained in the plane and have a trace of positive volume. -/
def fat : Set Loop := {L | volume (flat L.trace) ≠ 0}

theorem measurableSet_traces : MeasurableSet {p : ℂ × Loop | pt p.1 ∈ p.2.trace} :=
  P170.measurableSet_trace.preimage
    (measurable_snd.prodMk (OnePoint.continuous_coe.measurable.comp measurable_fst))

theorem measurableSet_fat : MeasurableSet fat := by
  have h := measurable_measure_prodMk_right (μ := (volume : Measure ℂ)) measurableSet_traces
  exact (h (measurableSet_singleton 0)).compl

theorem counting_eq_zero {Γ : LoopCollection} {B : Set Loop} (hB : MeasurableSet B) :
    S08.loopCounting Γ B = 0 ↔ ∀ i : Occurrence Γ, occurrenceLoop i ∉ B := by
  rw [S08.loopCounting, Measure.sum_apply _ hB, ENNReal.tsum_eq_zero]
  refine forall_congr' fun i => ?_
  rw [Measure.dirac_apply' _ hB]
  simp [indicator_apply]

theorem disk_null {R : ℝ} (hR : 0 < R) {ν : ProbabilityMeasure LoopCollection}
    (hν : S43.IsNestedCLE4In (S43.disk R) ν) :
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), S08.loopCounting Γ fat = 0 := by
  obtain ⟨W, hW, hWU, F, hF, he, hr⟩ := hν
  have hp : points W = Metric.ball (0 : ℂ) R :=
    (Set.image_injective.mpr (Option.some_injective ℂ)) hWU
  have h0 : volume (frontier (points W)) = 0 := by
    rw [hp, frontier_ball _ hR.ne']
    exact Measure.addHaar_sphere _ _ _
  have hm : MeasurableSet {Γ : LoopCollection | S08.loopCounting Γ fat = 0} :=
    ((Measure.measurable_coe measurableSet_fat).comp P13.counting_measurable)
      (measurableSet_singleton 0)
  rw [← he, ae_map_iff hF hm]
  have hU := P201.U6_1a_new
  filter_upwards [hr, P38.ae_all_node_properties_null hU.1 (P38.null_rootRegular hU.1)
    (fun _ hV b => P38.ae_rootRegular hU.1 hV b) hW 0] with h hh hk
  rw [counting_eq_zero measurableSet_fat]
  intro i hi
  apply hi
  obtain ⟨e, he⟩ := hh.1
  obtain ⟨s, rfl⟩ := e.surjective i
  have hs := (P38.s43_activeNode W 0 h s.1).1 s.2.2
  rw [(he s).2, P38.s43_nodeState, P38.frontier_onSphere_of_bounded
    (hW.2.subset (P38.node_domain_subset_root W 0 h s.1))]
  refine measure_mono_null ?_ (node_frontier_null h0 hk s.1 hs)
  rintro z ⟨w, hw, hz⟩
  exact OnePoint.coe_injective hz ▸ hw

#print axioms disk_null
end CriticalFK.P793
