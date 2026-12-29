import CriticalFK.P38RecursiveLaw

/-! Recursive transfer for geometric events measurable in the completion of
every finite measure. The ambient window is bounded, as in the disk task. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10

def FiniteUniversallyMeasurable {X : Type*} [MeasurableSpace X] (E : Set X) : Prop :=
  ∀ μ : Measure X, IsFiniteMeasure μ → NullMeasurableSet E μ

theorem FiniteUniversallyMeasurable.preimage {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {E : Set Y}
    (hE : FiniteUniversallyMeasurable E) {f : X → Y} (hf : Measurable f) :
    FiniteUniversallyMeasurable (f ⁻¹' E) := by
  intro μ hμ
  exact (hE (μ.map f) inferInstance).preimage ⟨hf, Measure.AbsolutelyContinuous.rfl⟩

def NullLocalProperty (R : (U : Window) → ℝ → Fld U → Prop) : Prop :=
  ∀ V : Window, Bornology.IsBounded (points V) →
    FiniteUniversallyMeasurable {p : Window × ℝ × Fld V |
      p.1 ≤ V ∧ R p.1 p.2.1 (restrictField p.1 p.2.2)}

theorem null_nodeProperty (hF : TwoValuedFamilySpec twoValuedFamily)
    {R : (U : Window) → ℝ → Fld U → Prop} (hR : NullLocalProperty R)
    (s : List ℕ) : NullLocalProperty (NodeProperty R s) := by
  intro V hV μ hμ
  have hm := measurable_ambientState hF V s
  have hh := (hR V hV).preimage
    (hm.fst.prodMk (hm.snd.prodMk measurable_snd.snd)) μ hμ
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  convert hle.nullMeasurableSet.inter
    ((measurableSet_ambientActive hF V s).compl.nullMeasurableSet.union hh) using 1
  ext p
  by_cases hp : p.1 ≤ V
  · simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, mem_preimage,
      hp, true_and, ambientActive_spec hp, ambientState_spec hp,
      NodeProperty, P202.restrict_restrict hp
        (node_domain_subset_root p.1 p.2.1 (restrictField p.1 p.2.2) s),
      or_iff_not_imp_left, not_not]
    constructor
    · intro hr ha
      exact ⟨(node_domain_subset_root p.1 p.2.1 (restrictField p.1 p.2.2) s).trans hp,
        hr ha⟩
    · intro hr ha
      exact (hr ha).2
  · simp only [mem_ofPred_eq, mem_inter_iff, hp, false_and]

theorem nullSet_cellProperty {R : (U : Window) → ℝ → Fld U → Prop}
    (hR : NullLocalProperty R) {U : Window} (hU : Bornology.IsBounded (points U))
    (i : ℕ) : FiniteUniversallyMeasurable
      {p : Layer × Fld U | CellIndex U p.1 i →
        R (cell U p.1 i) (p.1.label i) (restrictField (cell U p.1 i) p.2)} := by
  intro μ hμ
  have hA : Measurable (fun p : Layer × Fld U => (U, p.1)) :=
    measurable_const.prodMk measurable_fst
  have hc := (P202.measurable_cell i).comp hA
  have hl : Measurable (fun p : Layer × Fld U => p.1.label i) :=
    (P202.measurable_label_apply i).comp measurable_fst
  have hh := (hR U hU).preimage (hc.prodMk (hl.prodMk measurable_snd)) μ hμ
  convert (hA (P202.measurableSet_cellIndex i)).compl.nullMeasurableSet.union hh using 1
  ext p
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage,
    Function.comp_apply, P202.cell_le', true_and, or_iff_not_imp_left, not_not]

theorem ae_cell_property_null (hF : TwoValuedFamilySpec twoValuedFamily)
    {R : (U : Window) → ℝ → Fld U → Prop} (hR : NullLocalProperty R)
    (hfresh : ∀ V : Window, P25.BoundedDisk V → ∀ c : ℝ,
      ∀ᵐ k ∂gffLaw V (fun _ => c), R V c k)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ i, CellIndex U (rootLayer U c h) i →
      R (cell U (rootLayer U c h) i) ((rootLayer U c h).label i)
        (restrictField (cell U (rootLayer U c h) i) h) := by
  let P := (gffLaw U (fun _ => c)).map (fun h => (h, rootLayer U c h))
  have hP := (rootLayer_map hF hU c).2
  have : IsProbabilityMeasure P := hP.1
  apply ae_all_iff.2
  intro i
  apply ae_graph_of_fibre_null (measurable_rootLayer hF U c) (P := P) rfl
    (nullSet_cellProperty hR hU.2 i (P.map Prod.swap) inferInstance)
  filter_upwards [hP.2.2.1, P202.fibre_cell (P202.admissible_of_dirichlet (Or.inl hU)) hP]
    with x hx hcell
  by_cases hi : CellIndex U x.2 i
  · have hV := boundedDisk_cell hU hx.1 hx.2.2.1 hi
    have hh := hfresh (cell U x.2 i) hV (x.2.label i)
    rw [← hcell i hi] at hh
    have hr := ae_of_ae_map
      (Lib.N2_3R.measurable_restrictField (P202.cell_le' U x.2 i)).aemeasurable hh
    exact hr.mono fun k hk _ => hk
  · exact ae_of_all _ fun _ h => (hi h).elim

theorem ae_node_property_null (hF : TwoValuedFamilySpec twoValuedFamily)
    {R : (U : Window) → ℝ → Fld U → Prop} (hR : NullLocalProperty R)
    (hfresh : ∀ V : Window, P25.BoundedDisk V → ∀ c : ℝ,
      ∀ᵐ k ∂gffLaw V (fun _ => c), R V c k) (s : List ℕ) :
    ∀ U : Window, P25.BoundedDisk U → ∀ c : ℝ,
      ∀ᵐ h ∂gffLaw U (fun _ => c), NodeProperty R s U c h := by
  induction s using List.reverseRecOn with
  | nil =>
    intro U hU c
    filter_upwards [hfresh U hU c] with h hh
    simpa only [NodeProperty, nodeState, ActiveNode, true_implies, P202.restrict_self] using hh
  | append_singleton s i ih =>
    intro U hU c
    filter_upwards [ae_cell_property_null hF (null_nodeProperty hF hR s) ih hU c]
      with h hh
    exact (nodeProperty_singleton_append U c h s i).2 (hh i)

theorem ae_all_node_properties_null (hF : TwoValuedFamilySpec twoValuedFamily)
    {R : (U : Window) → ℝ → Fld U → Prop} (hR : NullLocalProperty R)
    (hfresh : ∀ V : Window, P25.BoundedDisk V → ∀ c : ℝ,
      ∀ᵐ k ∂gffLaw V (fun _ => c), R V c k)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ s, ActiveNode U c h s →
      R (nodeState U c h s).1 (nodeState U c h s).2
        (restrictField (nodeState U c h s).1 h) :=
  ae_all_iff.2 fun s => ae_node_property_null hF hR hfresh s U hU c

#print axioms ae_cell_property_null
#print axioms ae_all_node_properties_null

end CriticalFK.P38
