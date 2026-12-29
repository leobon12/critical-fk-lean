import CriticalFK.P348Run
import Mathlib.Probability.ProductMeasure

/-! P348: independent seeds read along injective codes, and split into the first one and the rest. -/
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P348

/-- Independent copies read through an injective map of the indices are independent copies. -/
theorem infinitePi_reindex {ι κ X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {e : κ → ι}
    (he : Function.Injective e) :
    (Measure.infinitePi fun _ : ι => μ).map (fun ω k => ω (e k)) = Measure.infinitePi fun _ : κ => μ := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm : Measurable fun (ω : ι → X) (k : κ) => ω (e k) := measurable_pi_iff.2 fun k => measurable_pi_apply _
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let t' : ι → Set X := fun i => if h : ∃ k, e k = i then t h.choose else univ
  have h1 : ∀ k, t' (e k) = t k := fun k => by
    have h : ∃ k', e k' = e k := ⟨k, rfl⟩
    simp only [t', dif_pos h]
    rw [he h.choose_spec]
  have ht' : ∀ i, MeasurableSet (t' i) := fun i => by
    simp only [t']; split_ifs
    · exact ht _
    · exact MeasurableSet.univ
  have h2 : (fun (ω : ι → X) (k : κ) => ω (e k)) ⁻¹' (s : Set κ).pi t = ((s.image e : Finset ι) : Set ι).pi t' := by
    ext ω
    simp only [mem_preimage, mem_pi, Finset.coe_image, forall_mem_image, h1]
  rw [h2, Measure.infinitePi_pi _ fun i _ => ht' i, Finset.prod_image fun a _ b _ h => he h]
  exact Finset.prod_congr rfl fun k _ => by rw [h1]

variable {X : Type*} [MeasurableSpace X]

/-- The first one and the others. -/
theorem infinitePi_head_tail (μ : Measure X) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun ω => (ω 0, fun n => ω (n + 1))) = μ.prod (Measure.infinitePi fun _ : ℕ => μ) := by
  have hm : Measurable fun ω : ℕ → X => (ω 0, fun n => ω (n + 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun n => measurable_pi_apply _)
  let cons : X × (ℕ → X) → ℕ → X := fun p n => Nat.casesOn n p.1 p.2
  have hc : Measurable cons := measurable_pi_iff.2 fun n => by
    cases n with
    | zero => exact measurable_fst
    | succ n => exact (measurable_pi_apply n).comp measurable_snd
  have h1 : (μ.prod (Measure.infinitePi fun _ : ℕ => μ)).map cons = Measure.infinitePi fun _ : ℕ => μ := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.map_apply hc (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    -- enlarge the index set
    let N := s.sup id + 1
    have hsN : s ⊆ Finset.range (N + 1) := fun i hi => by
      have := Finset.le_sup (f := id) hi
      simp only [id, Finset.mem_range, N] at this ⊢; omega
    let t' : ℕ → Set X := fun i => if i ∈ s then t i else univ
    have ht' : ∀ i, MeasurableSet (t' i) := fun i => by simp only [t']; split_ifs; exacts [ht i, MeasurableSet.univ]
    have h2 : (s : Set ℕ).pi t = ((Finset.range (N + 1) : Finset ℕ) : Set ℕ).pi t' := by
      ext ω
      simp only [mem_pi, Finset.mem_coe, t']
      refine ⟨fun h i _ => ?_, fun h i hi => ?_⟩
      · split_ifs with hi
        · exact h i hi
        · trivial
      · have := h i (hsN hi)
        rwa [if_pos hi] at this
    have h3 : cons ⁻¹' ((Finset.range (N + 1) : Finset ℕ) : Set ℕ).pi t' =
        t' 0 ×ˢ ((Finset.range N : Finset ℕ) : Set ℕ).pi fun i => t' (i + 1) := by
      ext ⟨x, ω⟩
      simp only [mem_preimage, mem_pi, Finset.mem_coe, Finset.mem_range, mem_prod]
      refine ⟨fun h => ⟨h 0 (by omega), fun i hi => h (i + 1) (by omega)⟩, fun h i hi => ?_⟩
      cases i with
      | zero => exact h.1
      | succ i => exact h.2 i (by omega)
    rw [h2, h3, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht' (i + 1)]
    have h4 : ∏ i ∈ s, μ (t i) = ∏ i ∈ Finset.range (N + 1), μ (t' i) := by
      rw [← Finset.prod_subset hsN fun i _ hi => by simp only [t', if_neg hi, measure_univ]]
      exact Finset.prod_congr rfl fun i hi => by simp only [t', if_pos hi]
    rw [h4]
    exact ((Finset.prod_range_succ' (fun i => μ (t' i)) N).trans (mul_comm _ _)).symm
  conv_lhs => rw [← h1]
  rw [Measure.map_map hm hc]
  have : (fun ω : ℕ → X => (ω 0, fun n => ω (n + 1))) ∘ cons = id := rfl
  rw [this, Measure.map_id]

/-- Four independent pieces in another order. -/
theorem prod_swap4 {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    ((a.prod b).prod (c.prod d)).map (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) = (a.prod c).prod (b.prod d) := by
  have i1 : MeasurePreserving (fun p : B × (C × D) => (p.2.1, (p.1, p.2.2))) (b.prod (c.prod d)) (c.prod (b.prod d)) := by
    have k1 := (measurePreserving_prodAssoc b c d).symm
    have k2 := (Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d)
    have k3 := measurePreserving_prodAssoc c b d
    exact (k3.comp k2).comp k1
  have j1 := measurePreserving_prodAssoc a b (c.prod d)
  have j2 := (MeasurePreserving.id a).prod i1
  have j3 := (measurePreserving_prodAssoc a c (b.prod d)).symm
  exact ((j3.comp j2).comp j1).map_eq

/-- A split of two independent samples, piece by piece. -/
theorem split_prod {X₁ X₂ A₁ A₂ B₁ B₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace A₁] [MeasurableSpace A₂]
    [MeasurableSpace B₁] [MeasurableSpace B₂] {μ₁ : Measure X₁} {μ₂ : Measure X₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {a₁ : Measure A₁} {a₂ : Measure A₂} {b₁ : Measure B₁} {b₂ : Measure B₂} [IsProbabilityMeasure a₁] [IsProbabilityMeasure a₂]
    [IsProbabilityMeasure b₁] [IsProbabilityMeasure b₂] {f₁ : X₁ → A₁} {g₁ : X₁ → B₁} {f₂ : X₂ → A₂} {g₂ : X₂ → B₂}
    (mf₁ : Measurable f₁) (mg₁ : Measurable g₁) (mf₂ : Measurable f₂) (mg₂ : Measurable g₂)
    (h₁ : μ₁.map (fun x => (f₁ x, g₁ x)) = a₁.prod b₁) (h₂ : μ₂.map (fun x => (f₂ x, g₂ x)) = a₂.prod b₂) :
    (μ₁.prod μ₂).map (fun p => ((f₁ p.1, f₂ p.2), (g₁ p.1, g₂ p.2))) = (a₁.prod a₂).prod (b₁.prod b₂) := by
  have h3 := Measure.map_prod_map μ₁ μ₂ (mf₁.prodMk mg₁) (mf₂.prodMk mg₂)
  rw [h₁, h₂] at h3
  rw [← prod_swap4 a₁ b₁ a₂ b₂, h3, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end CriticalFK.P348
