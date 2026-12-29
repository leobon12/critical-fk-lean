import CriticalFK.P203FairHierarchy
import MoT.S06P8D

/-! Every first layer has infinitely many occupied cells. Enumerating them
by their rational indices gives a measurable, trace-only list, with no
inactive labels. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10 P38

theorem infinite_cells_of_null_trace {U : Window}
    (hne : (points U).Nonempty) (hb : Bornology.IsBounded (points U))
    {A : Layer} (hz : volume (A.trace ∩ points U) = 0)
    (hi : CellsInside U A) : {i | CellIndex U A i}.Infinite := by
  intro hf
  let K : Set ℂ := ⋃ i ∈ {i | CellIndex U A i},
    pt ⁻¹' closure (onSphere (cell U A i))
  have hK : IsClosed K := hf.isClosed_biUnion fun i _ =>
    isClosed_closure.preimage OnePoint.continuous_coe
  have hKU : K ⊆ points U := by
    rintro z ⟨_, ⟨i, rfl⟩, _, ⟨hai, rfl⟩, hz⟩
    obtain ⟨w, hw, he⟩ := hi i hai hz
    exact OnePoint.coe_injective he ▸ hw
  have hoff : points U \ K ⊆ A.trace ∩ points U := by
    rintro z ⟨hzU, hzk⟩
    refine ⟨?_, hzU⟩
    by_contra hzA
    obtain ⟨i, hzi⟩ := P202.exists_cell ⟨hzU, hzA⟩
    exact hzk (mem_iUnion₂.2 ⟨i, P202.index_of_mem hzi,
      subset_closure ⟨z, hzi, rfl⟩⟩)
  have he : points U \ K = ∅ :=
    ((U.isOpen.sdiff hK).measure_eq_zero_iff volume).1 (measure_mono_null hoff hz)
  have heq : points U = K := Subset.antisymm (sdiff_eq_empty.1 he) hKU
  have hcl : IsClosed (points U) := heq.symm ▸ hK
  rcases isClopen_iff.1 ⟨hcl, U.isOpen⟩ with he | he
  · exact hne.ne_empty he
  · exact NoncompactSpace.noncompact_univ
      (he ▸ Metric.isCompact_of_isClosed_isBounded hcl hb)

theorem ae_infinite_root_cells (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), {i | CellIndex U (rootLayer U c h) i}.Infinite := by
  have hP := (rootLayer_map hF.1 hU c).2
  have hm : Measurable (fun h : Fld U => (h, rootLayer U c h)) :=
    measurable_id.prodMk (measurable_rootLayer hF.1 U c)
  have hne : (points U).Nonempty := by
    obtain ⟨f, hf⟩ := hU.1
    obtain ⟨_, z, hz, _⟩ := hf.2.1.2.nonempty
    exact ⟨z, hz⟩
  filter_upwards [ae_of_ae_map hm.aemeasurable hP.2.2.1,
    ae_childClosureInside hF.1 hU c] with h hz hi
  apply infinite_cells_of_null_trace hne hU.2 hz.2.1
  intro i hai
  simpa only [nodeState_singleton, nodeState, P202.restrict_self, rootLayer] using
    hi [] i ((activeNode_singleton U c h i).2 hai)

def infiniteCellLayers (U : Window) : Set Layer :=
  {A | {i | CellIndex U A i}.Infinite}

theorem measurable_infiniteCellLayers (U : Window) : MeasurableSet (infiniteCellLayers U) := by
  have he : infiniteCellLayers U = ⋂ N : ℕ, ⋃ i : ℕ,
      {A : Layer | N ≤ i ∧ CellIndex U A i} := by
    ext A
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
    change (¬ {i | CellIndex U A i}.Finite) ↔ _
    rw [finite_nat_iff_eventually_absent]
    simp only [not_exists, not_forall, not_imp, not_not, mem_setOf_eq, exists_prop]
  rw [he]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun i =>
    (MeasurableSet.const (N ≤ i)).inter
      ((measurable_const.prodMk measurable_id) (P202.measurableSet_cellIndex i))

def activeCellEnumeration (U : Window) (A : Layer) : ℕ → ℕ :=
  Nat.nth (CellIndex U A)

theorem measurable_activeCellEnumeration (U : Window) :
    Measurable (activeCellEnumeration U) := by
  apply measurable_pi_iff.2
  intro k
  exact MoT.S06P8.measurable_nth
    (fun i => (measurable_const.prodMk measurable_id) (P202.measurableSet_cellIndex i)) k

theorem activeCellEnumeration_trace (U : Window) {A B : Layer}
    (ht : A.trace = B.trace) : activeCellEnumeration U A = activeCellEnumeration U B := by
  unfold activeCellEnumeration
  congr 1
  exact funext fun i => propext (cellIndex_of_trace_eq U ht i)

theorem activeCellEnumeration_injective {U : Window} {A : Layer}
    (hA : A ∈ infiniteCellLayers U) : Function.Injective (activeCellEnumeration U A) :=
  Nat.nth_injective hA

theorem activeCellEnumeration_active {U : Window} {A : Layer}
    (hA : A ∈ infiniteCellLayers U) (n : ℕ) :
    CellIndex U A (activeCellEnumeration U A n) := Nat.nth_mem_of_infinite hA n

theorem activeCellEnumeration_surjective {U : Window} {A : Layer} {i : ℕ}
    (hi : CellIndex U A i) : ∃ n, activeCellEnumeration U A n = i :=
  Nat.subset_range_nth hi

end CriticalFK.P203
