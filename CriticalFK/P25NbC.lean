import CriticalFK.P25NbB

/-! P25: neighbouring components of a two-valued set have different labels. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open scoped ENNReal Classical
namespace CriticalFK.P25
open S10

/-- **The cells of the layer** are the images of the cells of the tree. -/
theorem layer_cell {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
    {T : Tr} {B : ℝ} (h : T.Ok B) (A : Set Nd) (ω : Om) (c : ℝ) {n : ℕ}
    (hn : CellIndex U (mkL U φ c (T.rg A ω) (T.vf A ω)) n) :
    ∃ ν, T.bd A ω ν ∧ points (cell U (mkL U φ c (T.rg A ω) (T.vf A ω)) n) = φ '' V (T.ch ν ω) ∧
      (mkL U φ c (T.rg A ω) (T.vf A ω)).label n = c + (T.vl ν).1 := by
  have hD := h.rg_open A ω
  have hDH := h.rg_sub A ω
  obtain ⟨h1, h2⟩ := index_mem hφ hD hDH hn
  obtain ⟨ν, hν, hz⟩ := h.mem_cl h2
  have hV := (h.gd ν ω).V_sub
  have hVo := (h.gd ν ω).V_open
  have hzV : ig φ (rationalPoint n) ∈ V (T.ch ν ω) := by rwa [Tr.cl_eq hν] at hz
  have hr : φ (ig φ (rationalPoint n)) = rationalPoint n := (ig_right hφ (img_sub hφ hD hDH h1)).2
  refine ⟨ν, hν, ?_, by rw [mkL_label hφ hD hDH n hn, h.vf_eq hz]⟩
  rw [P202.points_cell hn]
  show connectedComponentIn (points U \ (mkL U φ c (T.rg A ω) (T.vf A ω)).trace) (rationalPoint n) = _
  rw [mkL_off hφ hD hDH]
  have hVr : V (T.ch ν ω) ⊆ T.rg A ω := fun w hw => mem_iUnion₂.2 ⟨ν, hν, hw⟩
  have hcon : IsPreconnected (φ '' V (T.ch ν ω)) := by
    refine IsPreconnected.image ?_ φ (hφ.1.continuousOn.mono hV)
    exact ((convex_halfSpace_im_gt (0 : ℝ)).isPreconnected).image _ (h.gd ν ω).diff.continuousOn
  refine Subset.antisymm ?_ (hcon.subset_connectedComponentIn ⟨_, hzV, hr⟩ (image_mono hVr))
  -- the other cells
  set O : Set ℂ := ⋃ κ, ⋃ _ : κ ≠ ν, T.cl A ω κ with hO
  have hOo : IsOpen O := isOpen_iUnion fun κ => isOpen_iUnion fun _ => (h.cl_props A ω).1 κ
  have hOH : O ⊆ H := iUnion_subset fun κ => iUnion_subset fun _ => (h.cl_props A ω).2.1 κ
  have hdis : Disjoint (φ '' V (T.ch ν ω)) (φ '' O) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    have e' : w' = w := hφ.2.injOn (hOH hw') (hV hw) e
    subst e'
    obtain ⟨κ, hκ, hw'⟩ := mem_iUnion₂.1 hw'
    exact disjoint_left.1 ((h.cl_props A ω).2.2.1 hκ) hw' (by rw [Tr.cl_eq hν]; exact hw)
  have hcov : φ '' T.rg A ω ⊆ φ '' V (T.ch ν ω) ∪ φ '' O := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨κ, hκ, hw⟩ := h.mem_cl hw
    by_cases e : κ = ν
    · subst e; exact Or.inl ⟨w, by rwa [Tr.cl_eq hκ] at hw, rfl⟩
    · exact Or.inr ⟨w, mem_iUnion₂.2 ⟨κ, e, hw⟩, rfl⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (image_open hφ hVo hV) (image_open hφ hOo hOH) hdis
    ((connectedComponentIn_subset _ _).trans hcov) ?_
  exact ⟨rationalPoint n, mem_connectedComponentIn h1, _, hzV, hr⟩

/-- The property of the labels. -/
def NbP (U : Window) (A : Layer) : Prop :=
  ∀ n m, CellIndex U A n → CellIndex U A m → n ≠ m → ∀ K : Set ℂ, IsConnected K → K.Nontrivial →
    K ⊆ points U → K ⊆ frontier (points (cell U A n)) → K ⊆ frontier (points (cell U A m)) →
    A.label n ≠ A.label m

/-- Cells only depend on the closed set. -/
theorem cell_congr {U : Window} {A A' : Layer} (h : A.trace = A'.trace) (n : ℕ) :
    (CellIndex U A n ↔ CellIndex U A' n) ∧ cell U A n = cell U A' n := by
  have h1 : rawCell U A n = rawCell U A' n := by unfold rawCell; rw [h]
  have h2 : CellIndex U A n ↔ CellIndex U A' n := by unfold CellIndex; rw [h, h1]
  exact ⟨h2, by unfold cell; rw [h1]; simp only [h2]⟩

theorem NbP.congr {U : Window} {A A' : Layer} (h : A.trace = A'.trace)
    (hl : ∀ n, CellIndex U A n → A.label n = A'.label n) (hA : NbP U A) : NbP U A' := by
  intro n m hn hm hnm K h1 h2 h3 h4 h5
  have hn' := (cell_congr h n).1.2 hn
  have hm' := (cell_congr h m).1.2 hm
  rw [← hl n hn', ← hl m hm']
  exact hA n m hn' hm' hnm K h1 h2 h3 (by rw [(cell_congr h n).2]; exact h4)
    (by rw [(cell_congr h m).2]; exact h5)

theorem T0_nbP {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
    {p : Pm} (c : ℝ) {ω : Om} (hn : Nice p ω) :
    NbP U (mkL U φ c ((T0 p).rg (Typed.Nf p (ty0 p)) ω) ((T0 p).vf (Typed.Nf p (ty0 p)) ω)) := by
  intro n m h1 h2 hnm K k1 k2 k3 k4 k5
  have hT := T0_ok p
  obtain ⟨ν, hν, e1, l1⟩ := layer_cell hφ hT _ ω c h1
  obtain ⟨ν', hν', e2, l2⟩ := layer_cell hφ hT _ ω c h2
  rw [l1, l2]
  have hne : ν ≠ ν' := by
    rintro rfl
    have hi := h1.1
    have hz : rationalPoint n ∈ points (cell U (mkL U φ c ((T0 p).rg (Typed.Nf p (ty0 p)) ω)
        ((T0 p).vf (Typed.Nf p (ty0 p)) ω)) n) := by
      rw [P202.points_cell h1]; exact mem_connectedComponentIn h1.1
    exact hnm (P202.cell_unique hz (by rw [e2, ← e1]; exact hz))
  have hcl : ∀ {κ : Nd}, K ⊆ closure (φ '' V ((T0 p).ch κ ω)) →
      IGBlueprint.pt '' (ig φ '' K) ⊆ closure ((T0 p).cs κ ω) := by
    rintro κ hK _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hT.cs_eq]
    refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, ?_, rfl⟩
    have h3 : ContinuousAt (ig φ) x :=
      (ig_diff hφ).continuousOn.continuousAt (U.isOpen.mem_nhds (k3 hx))
    have h4 := h3.continuousWithinAt.mem_closure_image (hK hx)
    refine closure_mono ?_ h4
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [ig_left hφ ((hT.gd κ ω).V_sub hw)]; exact hw
  have hinj : InjOn (ig φ) K := fun x hx y hy e => by
    rw [← (ig_right hφ (k3 hx)).2, ← (ig_right hφ (k3 hy)).2, e]
  have hL : IsConnected (IGBlueprint.pt '' (ig φ '' K)) :=
    (k1.image _ ((ig_diff hφ).continuousOn.mono k3)).image _ OnePoint.continuous_coe.continuousOn
  have hnt : (IGBlueprint.pt '' (ig φ '' K)).Nontrivial :=
    (k2.image_of_injOn hinj).image OnePoint.coe_injective
  have := T0_sep hn hν hν' hne hL hnt
    (hcl (by rw [e1] at k4; exact k4.trans frontier_subset_closure))
    (hcl (by rw [e2] at k5; exact k5.trans frontier_subset_closure))
  intro e; exact this (by linarith)

/-- **Neighbouring cells carry different labels.** -/
theorem neighbours (U : Window) (hU : BoundedDisk U) (c a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b)
    (F : Fld U → Layer) (hF : TwoValuedMap U c a b F) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n m, CellIndex U (F h) n → CellIndex U (F h) m → n ≠ m →
      ∀ K : Set ℂ, IsConnected K → K.Nontrivial → K ⊆ points U →
        K ⊆ frontier (points (cell U (F h) n)) → K ⊆ frontier (points (cell U (F h) m)) →
        (F h).label n ≠ (F h).label m := by
  obtain ⟨φ, hφ⟩ := exists_chart hU
  let p : Pm := ⟨a, b, ha, hb, hab⟩
  have := (T0_ok p).prob
  refine Rgn.transfer hφ hU (T0_rgn p) ha hb hab c hF (p := NbP U)
    (fun A A' h1 h2 h3 => h3.congr h1 h2) ?_
  filter_upwards [ae_nice p] with ω hω using T0_nbP hφ c hω

end CriticalFK.P25
