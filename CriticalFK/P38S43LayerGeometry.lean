import CriticalFK.P38S43Readout

/-! The single-layer geometry in U6.1a holds simultaneously in every active
cell. Countable size tests and compact-set hitting events make the random
domain event measurable. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10 ST3

theorem measurable_loopDiameter : Measurable Loop.diameter := by
  suffices h : LipschitzWith 2 Loop.diameter from h.continuous.measurable
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change |a.diameter - b.diameter| ≤ 2 * dLoop a b
  exact diameter_lipschitz a b

theorem finite_nat_iff_eventually_absent (E : Set ℕ) :
    E.Finite ↔ ∃ N, ∀ n, N ≤ n → n ∉ E := by
  constructor
  · intro hE
    obtain ⟨N, hN⟩ := hE.bddAbove
    exact ⟨N + 1, fun n hn h => by have := hN h; omega⟩
  · rintro ⟨N, hN⟩
    exact (finite_Iio N).subset fun n hn => lt_of_not_ge fun h => hN n h hn

theorem finite_large_iff_countable (A : ℕ → Prop) (w : ℕ → ℝ) :
    (∀ ε > 0, {i | A i ∧ ε < w i}.Finite) ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ i : ℕ, N ≤ i → A i → w i ≤ 1 / ((k : ℝ) + 1) := by
  constructor
  · intro hf k
    obtain ⟨N, hN⟩ := (finite_nat_iff_eventually_absent _).1
      (hf (1 / ((k : ℝ) + 1)) (by positivity))
    exact ⟨N, fun i hi ha => le_of_not_gt fun hw => hN i hi ⟨ha, hw⟩⟩
  · intro hf ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hf k
    apply (finite_nat_iff_eventually_absent _).2
    exact ⟨N, fun i hi hw => (hw.2.trans_le (hN i hi hw.1)).not_ge hk.le⟩

def ChildGeometry (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  (∀ ε > 0, {i : ℕ | CellIndex U (rootLayer U c h) i ∧
    ε < (compactJordanReader (windowBoundary (cell U (rootLayer U c h) i))).diameter}.Finite) ∧
  ∀ i j, CellIndex U (rootLayer U c h) i → CellIndex U (rootLayer U c h) j → i ≠ j →
    Disjoint (frontier (onSphere (cell U (rootLayer U c h) i)))
      (frontier (onSphere (cell U (rootLayer U c h) j)))

theorem hits_windowBoundary {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω → Window} (hW : Measurable W)
    (hb : ∀ ω, Bornology.IsBounded (points (W ω))) :
    Lib.N11_4.ChoiceMeas.Hits fun ω => frontier (onSphere (W ω)) := by
  intro O hO
  have he : {ω | (frontier (onSphere (W ω)) ∩ O).Nonempty} =
      W ⁻¹' {V | (frontier (points V) ∩ pt ⁻¹' O).Nonempty} := by
    ext ω
    rw [mem_ofPred_eq, frontier_onSphere_of_bounded (hb ω)]
    exact image_inter_nonempty_iff
  rw [he]
  exact hW (measurableSet_window_frontier_meets (hO.preimage OnePoint.continuous_coe))

theorem null_childGeometry (hF : TwoValuedFamilySpec twoValuedFamily) :
    NullLocalProperty ChildGeometry := by
  intro V hV μ hμ
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  let A (p : Window × ℝ × Fld V) (i : ℕ) := CellIndex p.1 (P202.firstLayer V p) i
  let C (p : Window × ℝ × Fld V) (i : ℕ) := guardedCell V p i
  let w (p : Window × ℝ × Fld V) (i : ℕ) :=
    (compactJordanReader (windowBoundary (C p i))).diameter
  have ha (i : ℕ) : MeasurableSet {p | A p i} :=
    (measurable_fst.prodMk (P202.measurable_firstLayer hF V))
      (P202.measurableSet_cellIndex i)
  have hc (i : ℕ) := measurable_guardedCell hF V i
  have hb (p : Window × ℝ × Fld V) (i : ℕ) := hV.subset (guardedCell_le V p i)
  have hw (i : ℕ) : Measurable fun p => w p i :=
    measurable_loopDiameter.comp (measurable_windowBoundaryLoop (hc i) (fun p => hb p i))
  have hf : MeasurableSet {p | ∀ ε > 0, {i : ℕ | A p i ∧ ε < w p i}.Finite} := by
    simp_rw [finite_large_iff_countable]
    simp only [ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ : N ≤ i =>
        (ha i).imp (measurableSet_le (hw i) measurable_const)
  have hd (i j : ℕ) : MeasurableSet {p | Disjoint (frontier (onSphere (C p i)))
      (frontier (onSphere (C p j)))} :=
    Lib.N11_4.ChoiceMeas.measurableSet_disjoint
      (hits_windowBoundary (hc i) (fun p => hb p i))
      (hits_windowBoundary (hc j) (fun p => hb p j))
      (fun _ => isClosed_frontier) (fun _ => isClosed_frontier)
  have hp : MeasurableSet {p | ∀ i j, A p i → A p j → i ≠ j →
      Disjoint (frontier (onSphere (C p i))) (frontier (onSphere (C p j)))} := by
    have hm := MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (ha i).imp ((ha j).imp ((MeasurableSet.const (i ≠ j)).imp (hd i j)))
    convert hm using 1
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
  convert (hle.inter (hf.inter hp)).nullMeasurableSet using 1
  ext p
  by_cases he : p.1 ≤ V
  · simp only [mem_ofPred_eq, mem_inter_iff, he, true_and, ChildGeometry,
      A, C, w, guardedCell, ite_true, P202.firstLayer_of_le he, rootLayer]
  · simp only [mem_ofPred_eq, mem_inter_iff, he, false_and]

theorem s43_layer_childGeometry (h : S43.U6_1a)
    (U : Window) (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ChildGeometry U c k := by
  have ht := ae_of_ae_map (rootLayer_map h.1 hU c).1.aemeasurable
    (h.2.2.1 U (Or.inl hU) hU.2 c)
  filter_upwards [ht] with k hk
  obtain ⟨Γ, hΓ, e, he⟩ := hk
  have hl (i : {i : ℕ // CellIndex U (rootLayer U c k) i}) :
      compactJordanReader (windowBoundary (cell U (rootLayer U c k) i)) =
        occurrenceLoop (e i) :=
    compactJordanReader_simple (he i).1 (he i).2.symm
  constructor
  · intro ε hε
    have hf := (finite_large_occurrences Γ ε hε).preimage e.injective.injOn
    have hf' := hf.image Subtype.val
    apply hf'.subset
    rintro i ⟨hi, hiw⟩
    refine ⟨⟨i, hi⟩, ?_, rfl⟩
    change ε < (occurrenceLoop (e ⟨i, hi⟩)).diameter
    rwa [← hl ⟨i, hi⟩]
  · intro i j hi hj hij
    rw [← (he ⟨i, hi⟩).2, ← (he ⟨j, hj⟩).2]
    exact hΓ.2 _ _ (fun heq => hij (congrArg Subtype.val (e.injective heq)))

theorem s43_ae_node_childGeometry (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ s, ActiveNode U c k s →
      ChildGeometry (nodeState U c k s).1 (nodeState U c k s).2
        (restrictField (nodeState U c k s).1 k) :=
  ae_all_node_properties_null h.1 (null_childGeometry h.1)
    (s43_layer_childGeometry h) hU c

theorem s43_ae_sibling_boundaries (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ s, ActiveNode U c k s →
      (∀ ε > 0, {i : ℕ | CellIndex (nodeState U c k s).1 (nodeLayer U c k s) i ∧
        ε < Metric.diam (frontier (onSphere (nodeState U c k (i :: s)).1))}.Finite) ∧
      ∀ i j, ActiveNode U c k (i :: s) → ActiveNode U c k (j :: s) → i ≠ j →
        Disjoint (frontier (onSphere (nodeState U c k (i :: s)).1))
          (frontier (onSphere (nodeState U c k (j :: s)).1)) := by
  filter_upwards [s43_ae_node_childGeometry h hU c, s43_ae_node_jordanTrace h hU c]
    with k hk hj s hs
  have hg := hk s hs
  constructor
  · intro ε hε
    apply (hg.1 ε hε).subset
    rintro i ⟨hi, hd⟩
    refine ⟨hi, ?_⟩
    have hr := (hj ⟨i :: s, List.cons_ne_nil _ _, hs, hi⟩).reader_spec.2
    change ε < Metric.diam (compactJordanReader
      (windowBoundary (nodeState U c k (i :: s)).1)).trace
    rwa [hr]
  · intro i j hi hj hij
    exact hg.2 i j hi.2 hj.2 hij

#print axioms null_childGeometry
#print axioms s43_ae_sibling_boundaries

end CriticalFK.P38
