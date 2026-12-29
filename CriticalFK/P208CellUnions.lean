import CriticalFK.P208LayerCount

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P208
open S10 P202

/-- A selected union of the distinct, rationally enumerated holes. Empty
and inactive indices contribute the empty open set. -/
def cellUnion (U : Window) (A : Layer) (I : Set ℕ) : Window :=
  ⨆ n : I, cell U A n

theorem mem_cellUnion {U : Window} {A : Layer} {I : Set ℕ} {z : ℂ} :
    z ∈ points (cellUnion U A I) ↔ ∃ n ∈ I, z ∈ points (cell U A n) := by
  simp [cellUnion, points]

theorem cellUnion_le (U : Window) (A : Layer) (I : Set ℕ) :
    cellUnion U A I ≤ P201.off U A := by
  intro z hz
  obtain ⟨n, -, hn⟩ := mem_cellUnion.1 hz
  rw [P201.cell_eq] at hn
  exact P201.cel_le _ _ hn

theorem cellUnion_le_parent (U : Window) (A : Layer) (I : Set ℕ) :
    cellUnion U A I ≤ U := (cellUnion_le U A I).trans (P201.off_le U A)

theorem cellUnion_partition (U : Window) (A : Layer) (I : Set ℕ) :
    Disjoint (points (cellUnion U A Iᶜ)) (points (cellUnion U A I)) ∧
    (P201.off U A : Set ℂ) =
      points (cellUnion U A Iᶜ) ∪ points (cellUnion U A I) := by
  constructor
  · rw [disjoint_left]
    intro z hz hz'
    obtain ⟨n, hn, hzn⟩ := mem_cellUnion.1 hz
    obtain ⟨m, hm, hzm⟩ := mem_cellUnion.1 hz'
    exact hn ((cell_unique hzn hzm).symm ▸ hm)
  · ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_cell hz
      by_cases hI : n ∈ I
      · exact Or.inr (mem_cellUnion.2 ⟨n, hI, hn⟩)
      · exact Or.inl (mem_cellUnion.2 ⟨n, hI, hn⟩)
    · intro hz
      exact hz.elim (fun h => cellUnion_le U A Iᶜ h) (fun h => cellUnion_le U A I h)

/-- All selected holes jointly retain their Gaussian prescription. -/
theorem cellUnion_chars {U : Window} (hU : Bornology.IsBounded (points U))
    {A : Layer} {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    (hκ : P201.Chars κ (layerMean U A) (P201.off U A)) (I : Set ℕ) :
    P201.Chars (κ.map (restrictField (cellUnion U A I)))
      (layerMean U A) (cellUnion U A I) := by
  obtain ⟨hd, he⟩ := cellUnion_partition U A I
  exact hole_restriction_chars hU (cellUnion_le_parent U A Iᶜ)
    (cellUnion_le_parent U A I) hd he hκ

/-- A count observed in a collar disjoint from the selected holes keeps
their joint field independent of that collar and the counted mark. -/
theorem cellUnion_count_product {U C : Window}
    (hU : Bornology.IsBounded (points U)) {A : Layer}
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ] (hC : C ≤ U)
    {B : ℝ} (hB : ∀ z, |layerMean U A z| ≤ B)
    (hκ : P201.Chars κ (layerMean U A) (P201.off U A))
    (I : Set ℕ) (hd : Disjoint (points C) (points (cellUnion U A I)))
    {Z : Type*} [MeasurableSpace Z] (K : Kernel (Fld C) Z) [IsSFiniteKernel K] :
    (κ.compProd (K.comap (restrictField C) (P201.res_meas hC))).map
      (fun x => (restrictField (cellUnion U A I) x.1, (restrictField C x.1, x.2))) =
      (κ.map (restrictField (cellUnion U A I))).prod
        ((κ.map (restrictField C)).compProd K) := by
  obtain ⟨hdv, he⟩ := cellUnion_partition U A I
  exact hole_collar_product hU (cellUnion_le_parent U A Iᶜ)
    (cellUnion_le_parent U A I) hC hdv hd he (measurable_layerMean_z U A) hB hκ K

/-- The simultaneous prescription for every union of holes and every
count in a disjoint collar. -/
def LayerCountLaw (U : Window) (κ : Measure (Fld U)) (A : Layer) : Prop :=
  (∀ I : Set ℕ, P201.Chars (κ.map (restrictField (cellUnion U A I)))
    (layerMean U A) (cellUnion U A I)) ∧
  ∀ (C : Window) (hC : C ≤ U) (I : Set ℕ),
    Disjoint (points C) (points (cellUnion U A I)) →
    ∀ (Z : Type) [MeasurableSpace Z] (K : Kernel (Fld C) Z), IsSFiniteKernel K →
      (κ.compProd (K.comap (restrictField C) (P201.res_meas hC))).map
        (fun x => (restrictField (cellUnion U A I) x.1, (restrictField C x.1, x.2))) =
        (κ.map (restrictField (cellUnion U A I))).prod
          ((κ.map (restrictField C)).compProd K)

/-- One common conull set supports all the selected unions and all
counting kernels. There is no uncountable intersection of conull sets. -/
theorem fibre_layer_count_law {U : Window}
    (hU : Bornology.IsBounded (points U)) {c a b : ℝ}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P) :
    ∀ᵐ x ∂P, LayerCountLaw U (P202.fibre U P x.2) x.2 := by
  filter_upwards [P202.fibre_char (P201.adm hU) hP, hP.2.2.1] with x hc hx
  refine ⟨cellUnion_chars hU hc, ?_⟩
  intro C hC I hd Z _ K hK
  have := hK
  exact cellUnion_count_product hU hC (P202.abs_layerMean_le hx.2.2.2) hc I hd K

end CriticalFK.P208
