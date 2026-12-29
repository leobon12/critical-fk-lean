import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! P488: product laws (one coordinate drawn again, choice of different coordinates, pairs), samplers, and one
subsequence along which countably many small quantities are summable. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P488

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- One coordinate is drawn again. -/
theorem update_law {J : Type} [Countable J] (ν : J → Measure X) [∀ i, IsProbabilityMeasure (ν i)] (i₀ : J) :
    MeasurePreserving (fun z : (J → X) × X => Function.update z.1 i₀ z.2)
      ((Measure.infinitePi ν).prod (ν i₀)) (Measure.infinitePi ν) := by
  have hm : Measurable fun z : (J → X) × X => Function.update z.1 i₀ z.2 := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i = i₀
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]; exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hbox : ∀ s : Finset J, MeasurableSet (Set.pi (s : Set J) t) := fun s =>
    MeasurableSet.pi (Finset.countable_toSet s) fun i _ => ht i
  rw [Measure.map_apply hm (hbox s)]
  by_cases hs : i₀ ∈ s
  · have e : (fun z : (J → X) × X => Function.update z.1 i₀ z.2) ⁻¹' Set.pi (s : Set J) t =
        Set.pi ((s.erase i₀ : Finset J) : Set J) t ×ˢ t i₀ := by
      ext ⟨x, c⟩
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, ?_⟩
        · have := h i hi.2; rwa [Function.update_of_ne hi.1] at this
        · have := h i₀ hs; rwa [Function.update_self] at this
      · rintro ⟨h1, h2⟩ i hi
        by_cases h : i = i₀
        · subst h; rwa [Function.update_self]
        · rw [Function.update_of_ne h]; exact h1 i ⟨h, hi⟩
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i, Finset.prod_erase_mul _ _ hs]
  · have e : (fun z : (J → X) × X => Function.update z.1 i₀ z.2) ⁻¹' Set.pi (s : Set J) t =
        Set.pi (s : Set J) t ×ˢ univ := by
      ext ⟨x, c⟩
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, mem_univ, and_true]
      refine forall₂_congr fun i hi => ?_
      have hne : i ≠ i₀ := by rintro rfl; exact hs hi
      rw [Function.update_of_ne hne]
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i, measure_univ, mul_one]

/-- Different coordinates of a family of copies are again a family of copies. -/
theorem select_law {J K : Type} [Countable K] (ν : Measure X) [IsProbabilityMeasure ν] {e : K → J}
    (he : Function.Injective e) :
    MeasurePreserving (fun (x : J → X) (i : K) => x (e i))
      (Measure.infinitePi fun _ : J => ν) (Measure.infinitePi fun _ : K => ν) := by
  have hm : Measurable fun (x : J → X) (i : K) => x (e i) := Measurable.of_eval fun i => measurable_pi_apply _
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi (Finset.countable_toSet s) fun i _ => ht i)]
  set t' : J → Set X := fun j => if h : ∃ i, e i = j then t h.choose else univ with ht'
  have h1 : ∀ i, t' (e i) = t i := fun i => by
    have h : ∃ i', e i' = e i := ⟨i, rfl⟩
    simp only [ht', h, dite_true, he h.choose_spec]
  have e1 : (fun (x : J → X) (i : K) => x (e i)) ⁻¹' Set.pi (s : Set K) t =
      Set.pi ((s.map ⟨e, he⟩ : Finset J) : Set J) t' := by
    ext x
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, h1]
  have h2 : ∀ j, MeasurableSet (t' j) := fun j => by
    simp only [ht']; split_ifs; exacts [ht _, MeasurableSet.univ]
  rw [e1, Measure.infinitePi_pi _ fun i _ => h2 i, Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => by simp only [Function.Embedding.coeFn_mk, h1]

/-- Two independent families are one family of pairs. -/
theorem pair_law {J : Type} [Countable J] (α : Measure X) (β : Measure Y) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] :
    MeasurePreserving (fun (z : (J → X) × (J → Y)) (i : J) => (z.1 i, z.2 i))
      ((Measure.infinitePi fun _ : J => α).prod (Measure.infinitePi fun _ : J => β))
      (Measure.infinitePi fun _ : J => α.prod β) := by
  have hm : Measurable fun (z : (J → X) × (J → Y)) (i : J) => (z.1 i, z.2 i) := by fun_prop
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hbox := MeasurableSet.pi (Finset.countable_toSet s) fun i _ => ht i
  rw [Measure.map_apply hm hbox, Measure.prod_apply (hm hbox)]
  have hb : ∀ i, Measurable fun a : X => β (Prod.mk a ⁻¹' t i) := fun i => measurable_measure_prodMk_left (ht i)
  have e : ∀ x : J → X, (Measure.infinitePi fun _ : J => β)
      (Prod.mk x ⁻¹' ((fun (z : (J → X) × (J → Y)) (i : J) => (z.1 i, z.2 i)) ⁻¹' Set.pi (s : Set J) t)) =
      ∏ i ∈ s, β (Prod.mk (x i) ⁻¹' t i) := fun x =>
    Measure.infinitePi_pi (μ := fun _ : J => β) (t := fun i => Prod.mk (x i) ⁻¹' t i)
      fun i _ => measurable_prodMk_left (ht i)
  simp_rw [e]
  have hi : iIndepFun (fun (i : J) (x : J → X) => β (Prod.mk (x i) ⁻¹' t i)) (Measure.infinitePi fun _ : J => α) :=
    iIndepFun_infinitePi (P := fun _ : J => α) (X := fun i a => β (Prod.mk a ⁻¹' t i)) fun i => hb i
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ hi fun i => (hb i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.prod_apply (ht i)]
  have h2 := lintegral_map (μ := Measure.infinitePi fun _ : J => α) (hb i) (measurable_pi_apply i)
  rw [Measure.infinitePi_map_eval] at h2
  exact h2.symm

/-- A law on a standard Borel space is the law of a function of a uniform number. -/
theorem exists_sampler [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ f : I → X, Measurable f ∧ (volume : Measure I).map f = μ := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨f, hf, h⟩ := Kernel.exists_measurable_map_eq_unitInterval (Kernel.const Unit μ)
  exact ⟨f (), hf.comp measurable_prodMk_left, by simpa using h ()⟩

/-- Events which almost surely stop to occur have small probability. -/
theorem measure_tendsto_zero {μ : Measure X} [IsFiniteMeasure μ] {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ A n) : Tendsto (fun n => μ (A n)) atTop (𝓝 0) := by
  have h1 := tendsto_lintegral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ≥0∞))
    (F := fun n => (A n).indicator fun _ => 1) (f := fun _ => 0)
    (fun n => measurable_const.indicator (hA n)) (fun n => .of_forall fun x => indicator_le_self' (by simp) x)
    (by simp) (h.mono fun x hx => tendsto_const_nhds.congr' (hx.mono fun n hn => by simp [hn]))
  simpa [lintegral_indicator_const (hA _)] using h1

/-- One subsequence for countably many quantities. -/
theorem exists_summable_subseq {φ : ℕ → ℕ → ℝ≥0∞} (h1 : ∀ j n, φ j n ≤ 1)
    (h : ∀ j, Tendsto (φ j) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j, ∑' m, φ j (s m) ≠ ⊤ := by
  have h2 : ∀ m : ℕ, ∀ᶠ n in atTop, ∀ j ∈ Set.Iic m, φ j n ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := fun m =>
    (Filter.eventually_all_finite (Set.finite_Iic m)).2 fun j _ =>
      (h j).eventually_le_const (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨s, hs, H⟩ := extraction_forall_of_eventually h2
  refine ⟨s, hs, fun j => ?_⟩
  have h3 : ∀ m, φ j (s m) ≤ (if m ∈ Finset.range j then 1 else 0) + ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    intro m
    by_cases hm : m ∈ Finset.range j
    · rw [ite_eq_left hm]; exact (h1 _ _).trans le_self_add
    · rw [ite_eq_right hm, zero_add]
      exact H m j (not_lt.1 fun h => hm (Finset.mem_range.2 h))
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h3)
  rw [ENNReal.tsum_add]
  refine ENNReal.add_ne_top.2 ⟨?_, (summable_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_ofReal_ne_top⟩
  rw [tsum_eq_sum (s := Finset.range j) fun m hm => ite_eq_right hm]
  exact ENNReal.sum_ne_top.2 fun m _ => by split_ifs <;> simp

end CriticalFK.P488
