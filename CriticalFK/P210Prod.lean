import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! P210 (Lemma 6.5): countable products of laws. Pure measure theory. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P210

/-- Two independent families, read coordinate by coordinate. -/
theorem zip_law {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (A : ι → Measure α) (B : ι → Measure β)
    [∀ i, IsProbabilityMeasure (A i)] [∀ i, IsProbabilityMeasure (B i)] :
    ((Measure.infinitePi A).prod (Measure.infinitePi B)).map (fun p i => (p.1 i, p.2 i)) =
      Measure.infinitePi fun i => (A i).prod (B i) := by
  have hz : Measurable fun (p : (ι → α) × (ι → β)) i => (p.1 i, p.2 i) := by fun_prop
  refine (Measure.isProjectiveLimit_infinitePi fun i => (A i).prod (B i)).unique (fun s => ?_) |>.symm
  rw [Measure.map_map (by fun_prop) hz]
  have h1 : (s.restrict ∘ fun (p : (ι → α) × (ι → β)) i => (p.1 i, p.2 i)) =
      (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘ Prod.map s.restrict s.restrict := rfl
  rw [h1, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.infinitePi_map_restrict,
    Measure.infinitePi_map_restrict]
  exact (measurePreserving_arrowProdEquivProdArrow α β s (fun i => A i) fun i => B i).symm.map_eq

/-- Independent variables at the indices of a set and fresh noise elsewhere. -/
theorem mix_law {ι X Y : Type*} [Countable ι] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure X} [IsProbabilityMeasure P]
    (μ : ι → Measure Y) [∀ i, IsProbabilityMeasure (μ i)] (S : Set ι) {G : ι → X → Y} (hG : ∀ i ∈ S, Measurable (G i))
    (hi : iIndepFun (fun i : S => G i) P) (hl : ∀ i ∈ S, P.map (G i) = μ i) :
    (P.prod (Measure.infinitePi μ)).map (fun p i => if i ∈ S then G i p.1 else p.2 i) = Measure.infinitePi μ := by
  have hm : Measurable fun (p : X × (ι → Y)) i => if i ∈ S then G i p.1 else p.2 i := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i ∈ S
    · simp only [h, ite_true]; exact (hG i h).comp measurable_fst
    · simp only [h, ite_false]; fun_prop
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  have h1 : (fun (p : X × (ι → Y)) i => if i ∈ S then G i p.1 else p.2 i) ⁻¹' (Set.pi s t) =
      (⋂ i ∈ s.subtype (· ∈ S), G i ⁻¹' t i) ×ˢ (Set.pi (s.filter (· ∉ S)) t) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, mem_iInter, Finset.mem_subtype, Subtype.forall,
      Finset.mem_filter]
    constructor
    · refine fun h => ⟨fun i hi his => ?_, fun i hi => ?_⟩
      · simpa [hi] using h i his
      · simpa [hi.2] using h i hi.1
    · rintro ⟨h1, h2⟩ i his
      by_cases h : i ∈ S
      · simpa [h] using h1 i h his
      · simpa [h] using h2 i ⟨his, h⟩
  rw [h1, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i,
    hi.measure_inter_preimage_eq_mul (s.subtype (· ∈ S)) (sets := fun i => t i) fun i _ => ht i]
  have h2 : ∏ i ∈ s.subtype (· ∈ S), P (G i ⁻¹' t i) = ∏ i ∈ s.filter (· ∈ S), μ i (t i) := by
    rw [← Finset.subtype_map, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    show P (G i ⁻¹' t i) = μ i (t i)
    rw [← hl i i.2, Measure.map_apply (hG i i.2) (ht i)]
  rw [h2]
  exact Finset.prod_filter_mul_prod_filter_not s (· ∈ S) fun i => μ i (t i)

/-- A variable whose law given the first coordinate is always `ρ` is independent of it. -/
theorem fresh_law {X Y N Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace N] [MeasurableSpace Z]
    [StandardBorelSpace Y] [Nonempty Y] {P : Measure (X × Y)} [IsProbabilityMeasure P] {ν : Measure N} [IsProbabilityMeasure ν]
    {ρ : Measure Z} [IsProbabilityMeasure ρ] {F : X → Y × N → Z} (hF : Measurable fun p : (X × Y) × N => F p.1.1 (p.1.2, p.2))
    (h : ∀ᵐ x ∂P.fst, ((P.condKernel x).prod ν).map (F x) = ρ) :
    (P.prod ν).map (fun p => (p.1.1, F p.1.1 (p.1.2, p.2))) = P.fst.prod ρ := by
  have hm : Measurable fun p : (X × Y) × N => (p.1.1, F p.1.1 (p.1.2, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk hF
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hm (hs.prod ht)]
  have hE : MeasurableSet ((fun p : (X × Y) × N => (p.1.1, F p.1.1 (p.1.2, p.2))) ⁻¹' s ×ˢ t) := hm (hs.prod ht)
  rw [Measure.prod_apply hE]
  conv_lhs => rw [← P.disintegrate P.condKernel]
  rw [Measure.lintegral_compProd (measurable_measure_prodMk_left hE)]
  have h1 : ∀ᵐ x ∂P.fst, ∫⁻ y, ν (Prod.mk (x, y) ⁻¹' ((fun p : (X × Y) × N => (p.1.1, F p.1.1 (p.1.2, p.2))) ⁻¹' s ×ˢ t))
      ∂P.condKernel x = s.indicator (fun _ => ρ t) x := by
    filter_upwards [h] with x hx
    have hFx : Measurable (F x) := by
      have : Measurable fun q : Y × N => ((x, q.1), q.2) := by fun_prop
      exact hF.comp this
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, ← hx, Measure.map_apply hFx ht, Measure.prod_apply (hFx ht)]
      refine lintegral_congr fun y => ?_
      congr 1
      ext n
      simp [hxs]
    · rw [indicator_of_notMem hxs]
      refine (lintegral_congr fun y => ?_).trans lintegral_zero
      convert! measure_empty (μ := ν)
      ext n
      simp [hxs]
  rw [lintegral_congr_ae h1, lintegral_indicator hs, setLIntegral_const, mul_comm]

end CriticalFK.P210
