import CriticalFK.P38RecursiveLaw
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The actual GFF nesting tree has children at every active vertex.
Consequently every exact occurrence readout is infinite. This uses the
zero-area clause of the thin local-set prescription, not a CLE-law input. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10 ST3

def HasChild (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  ∃ i, CellIndex U (rootLayer U c h) i

theorem measurable_hasChild (hF : TwoValuedFamilySpec twoValuedFamily) :
    MeasurableLocalProperty HasChild := by
  intro V
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  have hm := measurable_fst.prodMk (P202.measurable_firstLayer hF V)
  have hi := MeasurableSet.iUnion fun i => hm (P202.measurableSet_cellIndex i)
  convert hle.inter hi using 1
  ext p
  by_cases hp : p.1 ≤ V
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, true_and, mem_iUnion, mem_preimage,
      P202.firstLayer_of_le hp, HasChild, rootLayer]
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, false_and]

theorem cellIndex_exists_of_null_trace {U : Window} (hU : (points U).Nonempty)
    {A : Layer} (hA : volume (A.trace ∩ points U) = 0) : ∃ i, CellIndex U A i := by
  have hpos : 0 < volume (points U) := U.isOpen.measure_pos volume hU
  have hoff : (points U \ A.trace).Nonempty := by
    by_contra hn
    have hs : points U ⊆ A.trace ∩ points U := fun z hz =>
      ⟨by_contra fun h => hn ⟨z, hz, h⟩, hz⟩
    exact hpos.ne' (measure_mono_null hs hA)
  obtain ⟨z, hz⟩ := hoff
  obtain ⟨i, hi⟩ := P202.exists_cell hz
  exact ⟨i, P202.index_of_mem hi⟩

theorem ae_hasChild (hF : TwoValuedFamilySpec twoValuedFamily)
    (U : Window) (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), HasChild U c h := by
  have hP := (rootLayer_map hF hU c).2
  have hm : Measurable (fun h : Fld U => (h, rootLayer U c h)) :=
    measurable_id.prodMk (measurable_rootLayer hF U c)
  have hne : (points U).Nonempty := by
    obtain ⟨f, hf⟩ := hU.1
    obtain ⟨_, z, hz, _⟩ := hf.2.1.2.nonempty
    exact ⟨z, hz⟩
  filter_upwards [ae_of_ae_map hm.aemeasurable hP.2.2.1] with h hh
  exact cellIndex_exists_of_null_trace hne hh.2.1

theorem ae_no_terminal_nodes (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ s, ActiveNode U c h s →
      ∃ i, ActiveNode U c h (i :: s) := by
  filter_upwards [ae_all_node_properties hF (measurable_hasChild hF)
    (ae_hasChild hF) hU c] with h hh s hs
  obtain ⟨i, hi⟩ := hh s hs
  exact ⟨i, hs, hi⟩

theorem activeIndex_infinite {U : Window} {c : ℝ} {h : Fld U}
    (hc : ∀ s, ActiveNode U c h s → ∃ i, ActiveNode U c h (i :: s)) :
    Infinite (ActiveIndex U c h) := by
  have hex : ∀ n : ℕ, ∃ s : List ℕ, ActiveNode U c h s ∧ s.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], trivial, rfl⟩
    | succ n ih =>
      obtain ⟨s, hs, hlen⟩ := ih
      obtain ⟨i, hi⟩ := hc s hs
      exact ⟨i :: s, hi, by simp only [List.length_cons, hlen]⟩
  let f (n : ℕ) : ActiveIndex U c h :=
    ⟨(hex (n + 1)).choose,
      (by intro he; have hh := (hex (n + 1)).choose_spec.2; rw [he] at hh; simp at hh),
      (hex (n + 1)).choose_spec.1⟩
  have hl (n : ℕ) : (f n).val.length = n + 1 := (hex (n + 1)).choose_spec.2
  apply Infinite.of_injective f
  intro n m he
  have hh := congrArg (fun s : ActiveIndex U c h => s.val.length) he
  rw [hl, hl] at hh
  omega

/-- Infinitely many occurrences, for any correct readout of this tree. -/
theorem ae_nested_readout_infinite (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ Γ : LoopCollection,
      IsNestedReadout U c h Γ → Infinite (Occurrence Γ) := by
  filter_upwards [ae_no_terminal_nodes hF hU c] with h hh Γ hΓ
  have := activeIndex_infinite hh
  obtain ⟨e, _⟩ := hΓ
  exact Infinite.of_injective e e.injective

#print axioms ae_hasChild
#print axioms ae_no_terminal_nodes
#print axioms ae_nested_readout_infinite

end CriticalFK.P38
