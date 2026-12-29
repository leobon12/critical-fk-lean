import CriticalFK.P38DomainDiameter
import CriticalFK.P38S43LayerGeometry
import CriticalFK.P38Tree

/-! Finiteness at every depth of the actual nesting tree, and the precise
remaining branch condition for finiteness over all depths. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38

def planeNodeWeight (U : Window) (c : ℝ) (k : Fld U) (s : List ℕ) : ℝ :=
  Metric.diam (points (nodeState U c k s).1)

theorem planeNodeWeight_parent {U : Window} (hU : Bornology.IsBounded (points U))
    (c : ℝ) (k : Fld U) (s : List ℕ) (i : ℕ) :
    planeNodeWeight U c k (i :: s) ≤ planeNodeWeight U c k s :=
  Metric.diam_mono (node_domain_subset_parent U c k s i) (node_domain_bounded hU c k s)

theorem activeNode_drop {U : Window} {c : ℝ} {k : Fld U} {s : List ℕ}
    (hs : ActiveNode U c k s) (n : ℕ) : ActiveNode U c k (s.drop n) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    cases s with
    | nil => trivial
    | cons i s => exact ih hs.1

theorem planeNodeWeight_drop {U : Window} (hU : Bornology.IsBounded (points U))
    (c : ℝ) (k : Fld U) (s : List ℕ) (n : ℕ) :
    planeNodeWeight U c k s ≤ planeNodeWeight U c k (s.drop n) := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    cases s with
    | nil => exact le_rfl
    | cons i s => exact (planeNodeWeight_parent hU c k s i).trans (ih s)

theorem finite_large_list_level {A : List ℕ → Prop} {w : List ℕ → ℝ}
    (hA : ∀ i s, A (i :: s) → A s)
    (hw : ∀ i s, w (i :: s) ≤ w s)
    (hc : ∀ s, A s → ∀ ε > 0, {i : ℕ | A (i :: s) ∧ ε ≤ w (i :: s)}.Finite)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    {s : List ℕ | s.length = n ∧ A s ∧ ε ≤ w s}.Finite := by
  induction n with
  | zero =>
    apply (finite_singleton ([] : List ℕ)).subset
    intro s hs
    exact List.length_eq_zero_iff.1 hs.1
  | succ n ih =>
    have hf := ih.biUnion fun s hs => (hc s hs.2.1 ε hε).image (fun i => i :: s)
    apply hf.subset
    rintro s ⟨hsn, hsA, hsw⟩
    cases s with
    | nil => simp at hsn
    | cons i s =>
      have hs : s ∈ {s : List ℕ | s.length = n ∧ A s ∧ ε ≤ w s} :=
        ⟨by simpa using hsn, hA i s hsA, hsw.trans (hw i s)⟩
      exact mem_iUnion₂.2 ⟨s, hs, mem_image_of_mem _ ⟨hsA, hsw⟩⟩

theorem s43_ae_finite_large_levels (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ n ε, 0 < ε →
      {s : List ℕ | s.length = n ∧ ActiveNode U c k s ∧
        ε ≤ planeNodeWeight U c k s}.Finite := by
  filter_upwards [s43_ae_sibling_boundaries h hU c] with k hk
  apply finite_large_list_level (fun _ _ hs => hs.1)
    (fun i s => planeNodeWeight_parent hU.2 c k s i)
  intro s hs
  have hf := finite_large_cells_of_frontiers hU.2
    (fun i => (nodeState U c k (i :: s)).1)
    (fun i => node_domain_subset_root U c k (i :: s))
    {i | S10.CellIndex (nodeState U c k s).1 (nodeLayer U c k s) i}
    (hk s hs).1
  intro ε hε
  apply (hf ε hε).subset
  rintro i ⟨hi, hw⟩
  exact ⟨hi.2, hw⟩

abbrev ActiveLevel (U : Window) (c : ℝ) (k : Fld U) (n : ℕ) :=
  {s : List ℕ // s.length = n ∧ ActiveNode U c k s}

def levelAncestor {U : Window} {c : ℝ} {k : Fld U} {i j : ℕ}
    (hij : i ≤ j) (s : ActiveLevel U c k j) : ActiveLevel U c k i :=
  ⟨s.val.drop (j - i), by rw [List.length_drop, s.property.1]; omega,
    activeNode_drop s.property.2 _⟩

theorem levelAncestor_refl {U : Window} {c : ℝ} {k : Fld U}
    (i : ℕ) (s : ActiveLevel U c k i) : levelAncestor le_rfl s = s := by
  apply Subtype.ext
  simp [levelAncestor]

theorem levelAncestor_trans {U : Window} {c : ℝ} {k : Fld U}
    (i j l : ℕ) (hij : i ≤ j) (hjl : j ≤ l) (s : ActiveLevel U c k l) :
    levelAncestor hij (levelAncestor hjl s) = levelAncestor (hij.trans hjl) s := by
  apply Subtype.ext
  simp only [levelAncestor, List.drop_drop]
  congr 1
  omega

/-- This condition concerns all compatible branches simultaneously. Shrinking
at each deterministic marked point alone does not supply it. -/
def BranchesShrink (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  ∀ f : (n : ℕ) → ActiveLevel U c k n,
    (∀ i j (hij : i ≤ j), levelAncestor hij (f j) = f i) →
    Tendsto (fun n => planeNodeWeight U c k (f n)) atTop (𝓝 0)

theorem finite_all_large_plane_of_branches {U : Window}
    (hU : Bornology.IsBounded (points U)) {c : ℝ} {k : Fld U}
    (hf : ∀ n ε, 0 < ε → {s : List ℕ | s.length = n ∧ ActiveNode U c k s ∧
      ε ≤ planeNodeWeight U c k s}.Finite)
    (hb : BranchesShrink U c k) {ε : ℝ} (hε : 0 < ε) :
    {s : List ℕ | ActiveNode U c k s ∧ ε ≤ planeNodeWeight U c k s}.Finite := by
  have hl (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      {s : ActiveLevel U c k n | δ ≤ planeNodeWeight U c k s}.Finite := by
    apply ((hf n δ hδ).preimage Subtype.val_injective.injOn).subset
    intro s hs
    exact ⟨s.property.1, s.property.2, hs⟩
  have hg := finite_large_nodes (@levelAncestor U c k) levelAncestor_refl
    levelAncestor_trans (fun n (s : ActiveLevel U c k n) => planeNodeWeight U c k s)
    (fun i j hij s => planeNodeWeight_drop hU c k s _) hl hb hε
  have hi := hg.image (fun p : (n : ℕ) × ActiveLevel U c k n => p.2.val)
  apply hi.subset
  rintro s ⟨hs, hw⟩
  exact ⟨⟨s.length, s, rfl, hs⟩, hw, rfl⟩

theorem finite_all_large_boundaries_of_branches {U : Window}
    (hU : Bornology.IsBounded (points U)) {c : ℝ} {k : Fld U}
    (hf : ∀ n ε, 0 < ε → {s : List ℕ | s.length = n ∧ ActiveNode U c k s ∧
      ε ≤ planeNodeWeight U c k s}.Finite)
    (hb : BranchesShrink U c k) (ε : ℝ) (hε : 0 < ε) :
    {s : ActiveIndex U c k |
      ε < Metric.diam (frontier (onSphere (nodeState U c k s).1))}.Finite := by
  obtain ⟨δ, hδ, hm⟩ := small_plane_small_spherical hU hε
  apply ((finite_all_large_plane_of_branches hU hf hb hδ).preimage
    Subtype.val_injective.injOn).subset
  intro s hs
  refine ⟨s.property.2, le_of_not_gt fun hsmall => ?_⟩
  have hdom := hm (nodeState U c k s).1 (node_domain_subset_root U c k s) hsmall.le
  exact hs.not_ge ((boundary_diameter_le_nodeWeight U c k s).trans hdom.le)

#print axioms s43_ae_finite_large_levels
#print axioms finite_all_large_boundaries_of_branches

end CriticalFK.P38
