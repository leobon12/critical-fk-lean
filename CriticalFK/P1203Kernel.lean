import CriticalFK.P1140Plan

/-! P1203: an integral identity on products passes to almost every fibre, for all events at once;
gluing over a countable cover. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P1203

/-- An integral identity on all products holds in almost every fibre, for all events. -/
theorem ae_fibre_zero {X Y L : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace L]
    [StandardBorelSpace L] {ν : Measure X} [IsFiniteMeasure ν] {κ : Kernel X Y} [IsMarkovKernel κ]
    {a : Y → L} (ha : Measurable a) {g : X × Y → ℂ} (hg : Measurable g) {M : ℝ} (hM : ∀ p, ‖g p‖ ≤ M)
    (H : ∀ (C : Set X) (B : Set L), MeasurableSet C → MeasurableSet B →
      ∫ p in C ×ˢ (a ⁻¹' B), g p ∂(ν ⊗ₘ κ) = 0) :
    ∀ᵐ x ∂ν, ∀ B : Set L, MeasurableSet B → ∫ y in a ⁻¹' B, g (x, y) ∂κ x = 0 := by
  have hf := measurableEmbedding_embeddingReal L
  have hgi : ∀ x, Integrable (fun y => g (x, y)) (κ x) := fun x =>
    Integrable.of_bound (hg.comp measurable_prodMk_left).aestronglyMeasurable M (ae_of_all _ fun y => hM _)
  -- one event
  have one : ∀ B : Set L, MeasurableSet B → ∀ᵐ x ∂ν, ∫ y in a ⁻¹' B, g (x, y) ∂κ x = 0 := by
    intro B hB
    have hm : StronglyMeasurable fun x => ∫ y in a ⁻¹' B, g (x, y) ∂κ x := by
      have h1 : StronglyMeasurable fun p : X × Y => (a ⁻¹' B).indicator (fun y => g (p.1, y)) p.2 := by
        have : (fun p : X × Y => (a ⁻¹' B).indicator (fun y => g (p.1, y)) p.2) =
            (Prod.snd ⁻¹' (a ⁻¹' B)).indicator g := by
          ext p; simp [indicator]
        rw [this]
        exact (hg.indicator (measurable_snd (ha hB))).stronglyMeasurable
      have h2 := h1.integral_kernel_prod_right' (κ := κ)
      simpa only [integral_indicator (ha hB)] using h2
    have hi : Integrable (fun x => ∫ y in a ⁻¹' B, g (x, y) ∂κ x) ν := by
      refine Integrable.of_bound hm.aestronglyMeasurable (M * 1) (ae_of_all _ fun x => ?_)
      refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun y _ => hM _).trans ?_
      exact mul_le_mul_of_nonneg_left measureReal_le_one ((norm_nonneg _).trans (hM (x, (κ x).nonempty_of_neZero.some)))
    refine hi.ae_eq_zero_of_forall_setIntegral_eq_zero fun C hC _ => ?_
    rw [← H C B hC hB, Measure.setIntegral_compProd hC (ha hB)]
    exact (Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ hM)).integrableOn
  let S : Set (Set L) := range fun q : ℚ => embeddingReal L ⁻¹' Iic (q : ℝ)
  have hS : S = preimage (embeddingReal L) '' (⋃ q : ℚ, {Iic (q : ℝ)}) := by
    rw [iUnion_singleton_eq_range, ← range_comp]; rfl
  have hgen : (inferInstance : MeasurableSpace L) = MeasurableSpace.generateFrom S := by
    rw [hS, ← MeasurableSpace.comap_generateFrom, ← Real.borel_eq_generateFrom_Iic_rat]
    exact hf.comap_eq.symm
  have hpi : IsPiSystem S := by
    rw [hS]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
    exact ⟨s ∩ t, Real.isPiSystem_Iic_rat s hs t ht (nonempty_of_nonempty_preimage hne), rfl⟩
  have h1 : ∀ᵐ x ∂ν, ∀ q : ℚ, ∫ y in a ⁻¹' (embeddingReal L ⁻¹' Iic (q : ℝ)), g (x, y) ∂κ x = 0 :=
    ae_all_iff.2 fun q => one _ (hf.measurable measurableSet_Iic)
  filter_upwards [h1, one univ MeasurableSet.univ] with x hx hu B hB
  rw [preimage_univ, Measure.restrict_univ] at hu
  induction B, hB using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic t ht => obtain ⟨q, rfl⟩ := ht; exact hx q
  | compl t ht h =>
    have := integral_add_compl (ha ht) (hgi x)
    rw [h, hu, zero_add] at this
    exact this
  | iUnion f hd hm h =>
    rw [preimage_iUnion, integral_iUnion (fun i => ha (hm i)) (fun i j hij => (hd hij).preimage a)
      (hgi x).integrableOn]
    simp [h]

/-- A function whose integrals vanish on all events inside each set of a countable cover. -/
theorem zero_of_cover {Y L ι : Type} [Countable ι] [MeasurableSpace Y] [MeasurableSpace L] {μ : Measure Y}
    {a : Y → L} (ha : Measurable a) {g : Y → ℂ} (hg : Integrable g μ) {D : ι → Set L}
    (hD : ∀ i, MeasurableSet (D i))
    (H : ∀ i B, MeasurableSet B → B ⊆ D i → ∫ y in a ⁻¹' B, g y ∂μ = 0)
    {B : Set L} (hB : MeasurableSet B) (hc : B ⊆ ⋃ i, D i) : ∫ y in a ⁻¹' B, g y ∂μ = 0 := by
  rcases isEmpty_or_nonempty ι with h0 | h0
  · have : B = ∅ := by simpa using hc
    simp [this]
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let T : ℕ → Set L := fun n => B ∩ disjointed (fun n => D (e n)) n
  have hT : ∀ n, MeasurableSet (T n) := fun n =>
    hB.inter (MeasurableSet.disjointed (fun n => hD (e n)) n)
  have hu : B = ⋃ n, T n := by
    rw [← inter_iUnion, iUnion_disjointed, he.iUnion_comp D]
    exact (inter_eq_left.2 hc).symm
  have hd : Pairwise (Function.onFun Disjoint fun n => a ⁻¹' T n) := fun i j hij =>
    ((disjoint_disjointed (fun n => D (e n)) hij).mono inter_subset_right inter_subset_right).preimage a
  rw [hu, preimage_iUnion, integral_iUnion (fun n => ha (hT n)) hd hg.integrableOn]
  have : ∀ n, ∫ y in a ⁻¹' T n, g y ∂μ = 0 := fun n =>
    H (e n) _ (hT n) (inter_subset_right.trans (disjointed_subset _ n))
  simp [this]

end CriticalFK.P1203
