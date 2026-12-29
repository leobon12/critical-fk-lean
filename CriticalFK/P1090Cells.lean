import CriticalFK.P203GenerationCells
import CriticalFK.P38RecursiveLaw
import CriticalFK.P201Conn
import CriticalFK.P201Back
import CriticalFK.P202Infinity

/-! P1090: almost surely all layers of the nesting tree are regular, for every Dirichlet domain (the
exterior side of a wall included); then the cells of every filled generation are the active nodes. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1090
open S10 P38 P201

/-- The first layer is regular, in a form which is measurable without a bounded window. -/
def LayerFine (V : Window) (A : Layer) : Prop :=
  frontier (points V) ⊆ A.trace ∧ A.trace ⊆ closure (points V) ∧
    volume (A.trace ∩ points V) = 0 ∧ Ring (off V A)

theorem LayerFine.reg {V : Window} {A : Layer} (h : LayerFine V A) : Reg V A :=
  ⟨h.1, h.2.1, h.2.2.1, by rw [← off_compl]; exact h.2.2.2.1⟩

theorem meas_layerFine : MeasurableSet {q : Window × Layer | LayerFine q.1 q.2} :=
  meas_fr.inter (meas_incl.inter (meas_nul.inter (meas_off meas_ring)))

/-- A bounded regular layer of a Dirichlet domain is fine (as in `P1145.ring_of`). -/
theorem ring_of {V : Window} (hV : IsDirichletDomain V) {A : Layer} (hA : Reg V A)
    (hb : Bornology.IsBounded A.trace) : P201.Ring (off V A) := by
  refine ⟨by rw [off_compl]; exact hA.2.2.2, ?_⟩
  rcases hV with h | h
  · exact Or.inl (h.2.subset (off_le _ _))
  · right
    rw [off_compl]
    exact hb.union (P202.bounded_compl h)

def RootFine (V : Window) (c : ℝ) (h : Fld V) : Prop := LayerFine V (rootLayer V c h)

theorem measurable_rootFine (hF : TwoValuedFamilySpec twoValuedFamily) :
    MeasurableLocalProperty RootFine := by
  intro V
  have h1 : Measurable fun p : Window × ℝ × Fld V => (p.1, P202.firstLayer V p) :=
    measurable_fst.prodMk (P202.measurable_firstLayer hF V)
  have h2 : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  convert h2.inter (h1 meas_layerFine) using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  refine and_congr_right fun h => ?_
  rw [P202.firstLayer_of_le h]; rfl

theorem tv_spec (hF : TwoValuedFamilySpec twoValuedFamily) {U : Window} (hU : IsDirichletDomain U)
    (c : ℝ) : TwoValuedMap U c (2 * heightGap) (2 * heightGap) (rootLayer U c) := by
  have hg := gap_pos
  exact hF.1 U hU c _ _ (by positivity) (by positivity) (by linarith)

theorem ae_rootFine (hF : TwoValuedFamilySpec twoValuedFamily) {U : Window} (hU : IsDirichletDomain U)
    (c : ℝ) : ∀ᵐ h ∂gffLaw U (fun _ => c), RootFine U c h := by
  have hT := tv_spec hF hU c
  have hm : AEMeasurable (fun h : Fld U => (h, rootLayer U c h)) (gffLaw U fun _ => c) :=
    (measurable_id.prodMk hT.1).aemeasurable
  filter_upwards [ae_of_ae_map hm hT.2.2.2.1, ae_of_ae_map hm (P202.ae_bounded_trace hU hT.2)] with h h1 h2
  have hr : Reg U (rootLayer U c h) := ⟨h1.1.1, h1.1.2.1, h1.2.1, h1.2.2.1⟩
  exact ⟨hr.1, hr.2.1, hr.2.2.1, ring_of hU hr h2⟩

/-- `P38.ae_cell_property` for all Dirichlet domains. -/
theorem ae_cell_property (hF : TwoValuedFamilySpec twoValuedFamily)
    {R : (U : Window) → ℝ → Fld U → Prop} (hR : MeasurableLocalProperty R)
    (hfresh : ∀ V : Window, IsDirichletDomain V → ∀ c : ℝ, ∀ᵐ k ∂gffLaw V (fun _ => c), R V c k)
    {U : Window} (hU : IsDirichletDomain U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ i, CellIndex U (rootLayer U c h) i →
      R (cell U (rootLayer U c h) i) ((rootLayer U c h).label i)
        (restrictField (cell U (rootLayer U c h) i) h) := by
  let P := (gffLaw U (fun _ => c)).map (fun h => (h, rootLayer U c h))
  have hP := (tv_spec hF hU c).2
  have : IsProbabilityMeasure P := hP.1
  apply ae_all_iff.2
  intro i
  apply ae_graph_of_fibre (measurable_rootLayer hF U c) (P := P) rfl (measurableSet_cellProperty hR U i)
  filter_upwards [hP.2.2.1, P202.ae_bounded_trace hU hP,
    P202.fibre_cell (P202.admissible_of_dirichlet hU) hP] with x hx hb hcell
  by_cases hi : CellIndex U x.2 i
  · have hh := hfresh (cell U x.2 i) (P202.dirichlet_cell hU hx.2.2.1 hb hi) (x.2.label i)
    rw [← hcell i hi] at hh
    have hr := ae_of_ae_map (Lib.N2_3R.measurable_restrictField (P202.cell_le' U x.2 i)).aemeasurable hh
    exact hr.mono fun k hk _ => hk
  · exact ae_of_all _ fun _ h => (hi h).elim

theorem ae_node_property (hF : TwoValuedFamilySpec twoValuedFamily)
    {R : (U : Window) → ℝ → Fld U → Prop} (hR : MeasurableLocalProperty R)
    (hfresh : ∀ V : Window, IsDirichletDomain V → ∀ c : ℝ, ∀ᵐ k ∂gffLaw V (fun _ => c), R V c k)
    (s : List ℕ) : ∀ U : Window, IsDirichletDomain U → ∀ c : ℝ,
      ∀ᵐ h ∂gffLaw U (fun _ => c), NodeProperty R s U c h := by
  induction s using List.reverseRecOn with
  | nil =>
    intro U hU c
    filter_upwards [hfresh U hU c] with h hh
    simpa only [NodeProperty, nodeState, ActiveNode, true_implies, P202.restrict_self] using hh
  | append_singleton s i ih =>
    intro U hU c
    filter_upwards [ae_cell_property hF (measurable_nodeProperty hF hR s) ih hU c] with h hh
    exact (nodeProperty_singleton_append U c h s i).2 (hh i)

/-- Every layer of the tree is regular. -/
def TreeFine (U : Window) (c : ℝ) (h : Fld U) : Prop := ∀ s, NodeProperty RootFine s U c h

theorem ae_treeFine (hF : TwoValuedFamilySpec twoValuedFamily) {U : Window} (hU : IsDirichletDomain U)
    (c : ℝ) : ∀ᵐ h ∂gffLaw U (fun _ => c), TreeFine U c h :=
  ae_all_iff.2 fun s => ae_node_property hF (measurable_rootFine hF) (fun _ hV c => ae_rootFine hF hV c) s U hU c

theorem measurable_treeFine (hF : TwoValuedFamilySpec twoValuedFamily) :
    MeasurableLocalProperty TreeFine := by
  intro V
  have e : {p : Window × ℝ × Fld V | p.1 ≤ V ∧ TreeFine p.1 p.2.1 (restrictField p.1 p.2.2)} =
      ⋂ s, {p : Window × ℝ × Fld V | p.1 ≤ V ∧ NodeProperty RootFine s p.1 p.2.1 (restrictField p.1 p.2.2)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, TreeFine]
    exact ⟨fun h s => ⟨h.1, h.2 s⟩, fun h => ⟨(h []).1, fun s => (h s).2⟩⟩
  rw [e]
  exact MeasurableSet.iInter fun s => measurable_nodeProperty hF (measurable_rootFine hF) s V

/-- **The cells of the filled generations are the active nodes**, samplewise. -/
theorem generation_cells {U : Window} {c : ℝ} {h : Fld U} (hf : TreeFine U c h) (n : ℕ) :
    P203.GenerationCells U c h n (P203.generationLayer U c n h) ∧ Reg U (P203.generationLayer U c n h) := by
  induction n with
  | zero =>
    refine ⟨P203.generationCells_zero U c h, ?_⟩
    have h1 := hf [] trivial
    simp only [nodeState, P202.restrict_self] at h1
    exact h1.reg
  | succ n ih =>
    have hG : GR U univ (recA U univ (HH (2 * heightGap) (2 * heightGap)) (P203.generationLayer U c n) h) := by
      refine ⟨ih.2, fun i hi _ => ?_⟩
      obtain ⟨s, -, ha, he⟩ := ih.1.2 i hi
      have h1 : LayerFine (nodeState U c h s).1 (nodeLayer U c h s) := hf s ha
      have h2 := h1.reg
      rw [P203.nodeLayer_eq_generation_filler hi he, he] at h2
      exact h2
    exact ⟨P203.generationCells_succ hG ih.1, fill_reg hG⟩

#print axioms generation_cells
#print axioms ae_treeFine
end CriticalFK.P1090
