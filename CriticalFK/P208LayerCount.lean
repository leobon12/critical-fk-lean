import CriticalFK.P208HoleLaw
import CriticalFK.P201Fill
import CriticalFK.P202Fibre

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P208
open S10 P202

/-- Removing one named component leaves an open complementary union of
components, including when the name denotes the empty component. -/
theorem cell_partition (U : Window) (A : Layer) (n : ℕ) :
    Disjoint (P201.rest (P201.off U A) n : Set ℂ) (cell U A n) ∧
    (P201.off U A : Set ℂ) =
      (P201.rest (P201.off U A) n : Set ℂ) ∪ (cell U A n) := by
  rw [P201.cell_eq]
  constructor
  · rw [disjoint_left]
    intro z hz hz'
    exact hz.2 (P201.mem_cel.1 hz').2.1
  · ext z
    constructor
    · intro hz
      by_cases he : P201.ix (P201.off U A) z = n
      · right
        rw [← he]
        exact P201.mem_cel_ix hz
      · exact Or.inl ⟨hz, he⟩
    · exact fun hz => hz.elim (fun h => h.1) (fun h => P201.cel_le _ _ h)

/-- A Gaussian layer prescription gives independence of an entire cell
from the field in any disjoint collar, including collars crossing the carpet. -/
theorem layer_cell_independent {U C : Window}
    (hU : Bornology.IsBounded (points U)) {A : Layer}
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ] (hC : C ≤ U)
    {B : ℝ} (hB : ∀ z, |layerMean U A z| ≤ B)
    (hκ : P201.Chars κ (layerMean U A) (P201.off U A))
    (n : ℕ) (hd : Disjoint (C : Set ℂ) (cell U A n)) :
    IndepFun (restrictField (U := U) (cell U A n))
      (restrictField (U := U) C) κ := by
  obtain ⟨hdv, he⟩ := cell_partition U A n
  exact hole_collar_independent (D := P201.rest (P201.off U A) n) hU
    (fun z hz => P201.off_le U A hz.1) (cell_le' U A n) hC hdv hd he
    (measurable_layerMean_z U A) hB hκ

/-- The cell field and the collar together with its mark have a product
law. The mark may encode a finite piece of a loop counting measure. -/
theorem layer_cell_count_product {U C : Window}
    (hU : Bornology.IsBounded (points U)) {A : Layer}
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ] (hC : C ≤ U)
    {B : ℝ} (hB : ∀ z, |layerMean U A z| ≤ B)
    (hκ : P201.Chars κ (layerMean U A) (P201.off U A))
    (n : ℕ) (hd : Disjoint (C : Set ℂ) (cell U A n))
    {Z : Type*} [MeasurableSpace Z]
    (K : Kernel (Fld C) Z) [IsSFiniteKernel K] :
    (κ.compProd (K.comap (restrictField (U := U) C) (P201.res_meas hC))).map
      (fun x => (restrictField (cell U A n) x.1, (restrictField (U := U) C x.1, x.2))) =
      (gffLaw (cell U A n) (fun _ => A.label n)).prod
        ((κ.map (restrictField (U := U) C)).compProd K) := by
  obtain ⟨hdv, he⟩ := cell_partition U A n
  apply hole_count_product (D := P201.rest (P201.off U A) n) hU (P201.off_le U A)
    (fun z hz => P201.off_le U A hz.1) (cell_le' U A n) hC hdv hd he
    (measurable_layerMean_z U A) hB
  · exact fun z hz => layerMean_of_mem hz
  · exact hκ

/-- A field law with all of its cell/collar counting identities. -/
def CellCountProduct (U : Window) (κ : Measure (Fld U)) (A : Layer) : Prop :=
  ∀ (C : Window) (hC : C ≤ U) (n : ℕ),
    Disjoint (C : Set ℂ) (cell U A n) →
    ∀ (Z : Type) [MeasurableSpace Z] (K : Kernel (Fld C) Z), IsSFiniteKernel K →
      (κ.compProd (K.comap (restrictField (U := U) C) (P201.res_meas hC))).map
        (fun y : Fld U × Z => (restrictField (cell U A n) y.1,
          (restrictField C y.1, y.2))) =
        (gffLaw (cell U A n) (fun _ => A.label n)).prod
          ((κ.map (restrictField C)).compProd K)

/-- The product identity holds simultaneously for every cell and every
disjoint collar in almost every layer fibre of a two-valued coupling.
The full characteristic prescription provides one common conull set. -/
theorem fibre_cell_count_product {U : Window}
    (hU : Bornology.IsBounded (points U)) {c a b : ℝ}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P) :
    ∀ᵐ x ∂P, CellCountProduct U (P202.fibre U P x.2) x.2 := by
  filter_upwards [P202.fibre_char (P201.adm hU) hP, hP.2.2.1] with x hc hx
  intro C hC n hd Z _ K hK
  letI := hK
  apply layer_cell_count_product hU hC
    (P202.abs_layerMean_le hx.2.2.2) ?_ n hd K
  exact hc

end CriticalFK.P208
