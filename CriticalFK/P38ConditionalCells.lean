import CriticalFK.P202Fibre
import IGBlueprint.Lib.N37_4FinGau

/-! The conditional fields in different cells of a two-valued set are
jointly independent. This uses the full conditional characteristic identity,
not merely the separate marginal laws of the cells. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

theorem cells_disjoint (U : Window) (A : Layer) {n m : ℕ} (hnm : n ≠ m) :
    Disjoint (points (cell U A n)) (points (cell U A m)) := by
  exact Set.disjoint_left.2 fun _ hn hm => hnm (P202.cell_unique hn hm)

theorem cell_complement_open (U : Window) (A : Layer) (n : ℕ) :
    IsOpen (points (P202.offL U A) \ points (cell U A n)) := by
  rw [P202.points_offL]
  by_cases hn : CellIndex U A n
  · rw [P202.points_cell hn]
    exact P202.isOpen_sdiff_component (P202.off_open U A) _
  · rw [P202.cell_of_not hn]
    simpa only [points, TopologicalSpace.Opens.coe_bot, sdiff_empty] using
      P202.off_open U A

/-- The same full-probability event works for every finite selection of cells. -/
theorem fibre_cells_independent {U : Window} (hU : ZBAdmissible U)
    {c a b : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P) :
    ∀ᵐ x ∂P, ∀ (n : ℕ) (i : Fin n → ℕ), Function.Injective i →
      iIndepFun (fun j (h : Fld U) => restrictField (U := U) (cell U x.2 (i j)) h)
        (P202.fibre U P x.2) := by
  filter_upwards [P202.fibre_char hU hP, hP.2.2.1] with x hx hg n i hi
  have hG : Lib.N37_4Fin.Gau (P202.offL U x.2) (P202.fibre U P x.2) id
      (regular U (layerMean U x.2)) := by
    intro φ
    rw [Lib.N25_2.regular_apply (P202.locInt_layerMean hg.2.2.2 (points U)),
      P202.points_offL]
    exact hx φ
  exact Lib.N37_4Fin.indep_parts hU (P202.offL_le U x.2) measurable_id hG
    (fun j => cell U x.2 (i j)) (fun j => P202.cell_le U x.2 (i j))
    (fun j => cell_complement_open U x.2 (i j))
    (fun j k hjk => cells_disjoint U x.2 (fun h => hjk (hi h)))

/-- The dependent product is formed after fixing the finite domain list. -/
def HasCellProductLaw {U : Window} (Q : Measure (Fld U))
    {n : ℕ} (C : Fin n → Window) (l : Fin n → ℝ) : Prop :=
  Q.map (fun h : Fld U => fun j : Fin n => restrictField (C j) h) =
    Measure.pi (fun j => gffLaw (C j) (fun _ => l j))

/-- Measurable readouts of a finite list of component fields are independent. -/
def IndependentCellReadouts {U : Window} (Q : Measure (Fld U))
    {n : ℕ} (C : Fin n → Window) : Prop :=
  ∀ (X : Fin n → Type) [∀ j, MeasurableSpace (X j)]
    (F : ∀ j, Fld (C j) → X j), (∀ j, Measurable (F j)) →
    iIndepFun (fun j (h : Fld U) => F j (restrictField (C j) h)) Q

/-- Product formula after a separate measurable readout in each component. -/
def HasCellReadoutProductLaw {U : Window} (Q : Measure (Fld U))
    {n : ℕ} (C : Fin n → Window) (l : Fin n → ℝ) : Prop :=
  ∀ (X : Fin n → Type) [∀ j, MeasurableSpace (X j)]
    (F : ∀ j, Fld (C j) → X j), (∀ j, Measurable (F j)) →
    Q.map (fun h : Fld U => fun j => F j (restrictField (C j) h)) =
      Measure.pi (fun j => (gffLaw (C j) (fun _ => l j)).map (F j))

theorem independent_readouts {U : Window} {Q : Measure (Fld U)}
    {n : ℕ} {C : Fin n → Window}
    (h : iIndepFun (fun j (h : Fld U) => restrictField (C j) h) Q) :
    IndependentCellReadouts Q C := by
  intro X mX F hF
  exact h.comp F hF

theorem cell_product {U : Window} {Q : Measure (Fld U)}
    {n : ℕ} {C : Fin n → Window} {l : Fin n → ℝ}
    (hC : ∀ j, C j ≤ U)
    (h : iIndepFun (fun j (h : Fld U) => restrictField (C j) h) Q)
    (hl : ∀ j, P202.FieldIn Q (C j) (l j)) : HasCellProductLaw Q C l := by
  unfold HasCellProductLaw
  rw [h.map_fun_eq_pi_map
    (fun j => (Lib.N2_3R.measurable_restrictField (hC j)).aemeasurable)]
  congr 1
  funext j
  exact hl j

theorem cell_readout_product {U : Window} {Q : Measure (Fld U)}
    {n : ℕ} {C : Fin n → Window} {l : Fin n → ℝ}
    (hC : ∀ j, C j ≤ U)
    (h : iIndepFun (fun j (h : Fld U) => restrictField (C j) h) Q)
    (hl : ∀ j, P202.FieldIn Q (C j) (l j)) :
    HasCellReadoutProductLaw Q C l := by
  intro X mX F hF
  have hr (j : Fin n) := Lib.N2_3R.measurable_restrictField (hC j)
  have he := (h.comp F hF).map_fun_eq_pi_map
    (fun j => ((hF j).comp (hr j)).aemeasurable)
  change Q.map (fun h => fun j => (F j ∘ restrictField (C j)) h) = _
  rw [he]
  congr 1
  funext j
  rw [← Measure.map_map (hF j) (hr j), hl j]

/-- The same event works for all finite lists and all measurable readouts. -/
theorem fibre_cell_readouts_independent {U : Window} (hU : ZBAdmissible U)
    {c a b : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P) :
    ∀ᵐ x ∂P, ∀ (n : ℕ) (i : Fin n → ℕ), Function.Injective i →
      IndependentCellReadouts (P202.fibre U P x.2) (fun j => cell U x.2 (i j)) := by
  filter_upwards [fibre_cells_independent hU hP] with x hx n i hi
  exact independent_readouts (hx n i hi)

/-- The conditional joint law is the product of the GFF laws, with the
actual random domains and their observed boundary heights. -/
theorem fibre_cells_product {U : Window} (hU : ZBAdmissible U)
    {c a b : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P) :
    ∀ᵐ x ∂P, ∀ (n : ℕ) (i : Fin n → ℕ), Function.Injective i →
      (∀ j, CellIndex U x.2 (i j)) →
      HasCellProductLaw (P202.fibre U P x.2)
        (fun j => cell U x.2 (i j)) (fun j => x.2.label (i j)) := by
  filter_upwards [fibre_cells_independent hU hP, P202.fibre_cell hU hP]
    with x hx hl n i hi hactive
  exact cell_product (fun j => P202.cell_le' U x.2 (i j))
    (hx n i hi) (fun j => hl (i j) (hactive j))

/-- Applying arbitrary measurable readouts cell by cell transports the
conditional product law to the product of their fresh GFF readout laws. -/
theorem fibre_cell_readouts_product {U : Window} (hU : ZBAdmissible U)
    {c a b : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P) :
    ∀ᵐ x ∂P, ∀ (n : ℕ) (i : Fin n → ℕ), Function.Injective i →
      (∀ j, CellIndex U x.2 (i j)) →
      HasCellReadoutProductLaw (P202.fibre U P x.2)
        (fun j => cell U x.2 (i j)) (fun j => x.2.label (i j)) := by
  filter_upwards [fibre_cells_independent hU hP, P202.fibre_cell hU hP]
    with x hx hl n i hi hactive
  exact cell_readout_product (fun j => P202.cell_le' U x.2 (i j))
    (hx n i hi) (fun j => hl (i j) (hactive j))

#print axioms fibre_cells_independent
#print axioms fibre_cell_readouts_independent
#print axioms fibre_cells_product
#print axioms fibre_cell_readouts_product

end CriticalFK.P38
