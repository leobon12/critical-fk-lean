import CriticalFK.P564Vanish
import CriticalFK.P564Topology
import CriticalFK.P664Kernel

/-! P1192: a reading which is close to an almost everywhere continuous function of a converging variable,
outside of countably many events of vanishing probability, converges in law. No FK content. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Classical
namespace CriticalFK.P1192

/-- Countably many vanishing events: more and more of them vanish together. -/
theorem diagonal {Z : Type*} [MeasurableSpace Z] {ν : ℕ → Measure Z} {E : ℕ → ℕ → Set Z}
    (h : ∀ n, Tendsto (fun j => ν j (E n j)) atTop (𝓝 0)) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      Tendsto (fun j => ν j (⋃ n < N j, E n j)) atTop (𝓝 0) := by
  have hU : ∀ n, Tendsto (fun j => ν j (⋃ m < n, E m j)) atTop (𝓝 0) := by
    intro n
    have h1 : Tendsto (fun j => ∑ m ∈ Finset.range n, ν j (E m j)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range n) fun m _ => h m
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun j => ?_
    have : (⋃ m < n, E m j) = ⋃ m ∈ Finset.range n, E m j := by simp
    simp only [this]
    exact measure_biUnion_finset_le _ _
  let A : ℕ → ℕ → Prop := fun j n => ν j (⋃ m < n, E m j) ≤ ((n:ℝ≥0∞) + 1)⁻¹
  have h0 : ∀ j, A j 0 := fun j => by simp [A]
  let N : ℕ → ℕ := fun j => Nat.findGreatest (A j) j
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    have hp : (0:ℝ≥0∞) < ((n:ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.2 (by finiteness)
    filter_upwards [(hU n).eventually (gt_mem_nhds hp), eventually_ge_atTop n] with j hj hn
    exact Nat.le_findGreatest hn hj.le
  refine ⟨N,hN,?_⟩
  have hinv : Tendsto (fun j => ((N j : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n:ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
      simpa using this
    exact h1.comp hN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ => zero_le) fun j => ?_
  exact Nat.findGreatest_spec (P := A j) (Nat.zero_le j) (h0 j)

/-- **Convergence in law of the reading H.** W is the converging variable with limit law ρ; outside of the
events E n the reading H j z tends to F w as soon as j goes to infinity and W j z to w. -/
theorem law_of_readings {Z X Y : Type*} [MeasurableSpace Z]
    [TopologicalSpace X] [MeasurableSpace X] [PseudoMetrizableSpace X] [T2Space X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : ℕ → Measure Z} (hν : ∀ j, IsProbabilityMeasure (ν j))
    {W : ℕ → Z → X} (hW : ∀ j, Measurable (W j)) {ρ : Measure X} (hρ : IsProbabilityMeasure ρ)
    (hlim : ∀ f : X →ᵇ ℝ, Tendsto (fun j => ∫ z, f (W j z) ∂ν j) atTop (𝓝 (∫ x, f x ∂ρ)))
    {H : ℕ → Z → Y} (hH : ∀ j, Measurable (H j)) {F : X → Y} (hF : Measurable F)
    (hc : ∀ᵐ w ∂ρ, ContinuousAt F w)
    {E : ℕ → ℕ → Set Z} (hE : ∀ n, Tendsto (fun j => ν j (E n j)) atTop (𝓝 0))
    (h : ∀ᵐ w ∂ρ, ∀ l : Filter (ℕ × Z), Tendsto Prod.fst l atTop →
      Tendsto (fun e => W e.1 e.2) l (𝓝 w) → (∀ n, ∀ᶠ e in l, e.2 ∉ E n e.1) →
        Tendsto (fun e => H e.1 e.2) l (𝓝 (F w)))
    (f : Y →ᵇ ℝ) : Tendsto (fun j => ∫ z, f (H j z) ∂ν j) atTop (𝓝 (∫ y, f y ∂ρ.map F)) := by
  obtain ⟨N,hN,hB⟩ := diagonal hE
  let B : ℕ → Set Z := fun j => toMeasurable (ν j) (⋃ n < N j, E n j)
  have hBm : ∀ j, MeasurableSet (B j) := fun j => measurableSet_toMeasurable _ _
  have hB0 : Tendsto (fun j => (ν j).real (B j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => ν j (B j)) atTop (𝓝 0) := hB.congr fun j => (measure_toMeasurable _).symm
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have hfm : Measurable f := f.continuous.measurable
  let D : ℕ → Z → ℝ := fun j z => f (H j z) - f (F (W j z))
  have hDm : ∀ j, Measurable (D j) := fun j =>
    (hfm.comp (hH j)).sub (hfm.comp (hF.comp (hW j)))
  have hDb : ∀ j z, |D j z| ≤ ‖f‖ + ‖f‖ := fun j z =>
    (abs_sub _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
  have hDi : ∀ j, Integrable (D j) (ν j) := fun j =>
    .of_bound (hDm j).aestronglyMeasurable _ (.of_forall fun z => hDb j z)
  have h1 : Tendsto (fun j => ∫ z, (B j)ᶜ.indicator (D j) z ∂ν j) atTop (𝓝 0) := by
    refine P564.integral_vanish hν hW hρ hlim (C := ‖f‖ + ‖f‖) (by positivity) (fun j z => ?_) ?_
    · by_cases hz : z ∈ B j
      · rw [indicator_of_notMem (notMem_compl_iff.2 hz), abs_zero]; positivity
      · rw [indicator_of_mem hz]; exact hDb j z
    · filter_upwards [h, hc] with w hw hcw ε hε
      let l : Filter (ℕ × Z) := comap Prod.fst atTop ⊓ comap (fun e => W e.1 e.2) (𝓝 w) ⊓
        𝓟 {e | e.2 ∉ B e.1}
      have l1 : Tendsto Prod.fst l atTop := tendsto_comap.mono_left (inf_le_left.trans inf_le_left)
      have l2 : Tendsto (fun e => W e.1 e.2) l (𝓝 w) :=
        tendsto_comap.mono_left (inf_le_left.trans inf_le_right)
      have l3 : ∀ n, ∀ᶠ e in l, e.2 ∉ E n e.1 := by
        intro n
        have a : ∀ᶠ e in l, e.2 ∉ B e.1 := (mem_principal_self _ : _ ∈ 𝓟 _) |> fun q => mem_inf_of_right q
        filter_upwards [a, l1.eventually (hN.eventually_gt_atTop n)] with e he hn hE
        exact he (subset_toMeasurable _ _ (mem_iUnion₂.2 ⟨n,hn,hE⟩))
      have t1 := (f.continuous.tendsto _).comp (hw l l1 l2 l3)
      have t2 := (f.continuous.tendsto _).comp (hcw.tendsto.comp l2)
      have t3 : ∀ᶠ e in l, |D e.1 e.2| < ε := by
        have := (t1.sub t2).abs
        rw [sub_self, abs_zero] at this
        exact this.eventually (gt_mem_nhds hε)
      obtain ⟨S,hS,T,hT,hST⟩ := mem_inf_iff_superset.1 t3
      obtain ⟨S1,hS1,S2,hS2,hSS⟩ := mem_inf_iff_superset.1 hS
      obtain ⟨V,hV,hVS⟩ := mem_comap.1 hS1
      obtain ⟨U,hU,hUS⟩ := mem_comap.1 hS2
      obtain ⟨M,hM⟩ := mem_atTop_sets.1 hV
      refine ⟨U,hU,M,fun j hj z hz => ?_⟩
      by_cases hb : z ∈ B j
      · rw [indicator_of_notMem (notMem_compl_iff.2 hb), abs_zero]; exact hε.le
      · rw [indicator_of_mem hb]
        exact le_of_lt (hST ⟨hSS ⟨hVS (hM j hj),hUS hz⟩,mem_principal.1 hT hb⟩ : (j,z) ∈ {e : ℕ × Z | _})
  have h2 : Tendsto (fun j => ∫ z, D j z ∂ν j) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j => (‖f‖ + ‖f‖) * (ν j).real (B j)) atTop (𝓝 0) := by
      simpa using hB0.const_mul (‖f‖ + ‖f‖)
    have h4 : ∀ j, |∫ z in B j, D j z ∂ν j| ≤ (‖f‖ + ‖f‖) * (ν j).real (B j) := fun j => by
      have := norm_setIntegral_le_of_norm_le_const (μ := ν j) (s := B j) (f := D j) (C := ‖f‖ + ‖f‖)
        (measure_lt_top _ _) fun z _ => hDb j z
      exact this
    have h5 : Tendsto (fun j => ∫ z in B j, D j z ∂ν j) atTop (𝓝 0) :=
      squeeze_zero_norm h4 h3
    have h6 := h5.add h1
    rw [add_zero] at h6
    refine h6.congr fun j => ?_
    rw [integral_indicator (hBm j).compl]
    exact integral_add_compl (hBm j) (hDi j)
  have h7 : Tendsto (fun j => ∫ z, f (F (W j z)) ∂ν j) atTop (𝓝 (∫ w, f (F w) ∂ρ)) := by
    let _ : MetricSpace X := metrizableSpaceMetric X
    have hp : ∀ j, IsProbabilityMeasure ((ν j).map (W j)) := fun j =>
      (Measure.isProbabilityMeasure_map_iff (hW j).aemeasurable).2 (hν j)
    have hwl : S12.WeakLimit (fun j => (ν j).map (W j)) ρ := by
      intro g hg hb
      obtain ⟨C,hC⟩ := hb.exists_norm_le
      let g' : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hg C fun x => hC _ ⟨x,rfl⟩
      refine (hlim g').congr fun j => ?_
      exact (integral_map (hW j).aemeasurable hg.measurable.aestronglyMeasurable).symm
    have := P664.weak_integral_ae_continuous hwl (f := fun w => f (F w)) (hfm.comp hF)
      (C := ‖f‖) (fun x => f.norm_coe_le_norm _)
      (hc.mono fun w hw => f.continuous.continuousAt.comp hw)
    refine this.congr fun j => ?_
    exact integral_map (hW j).aemeasurable (hfm.comp hF).aestronglyMeasurable
  rw [integral_map hF.aemeasurable hfm.aestronglyMeasurable]
  have h8 := h2.add h7
  rw [zero_add] at h8
  refine h8.congr fun j => ?_
  have i1 : Integrable (fun z => f (H j z)) (ν j) :=
    .of_bound (hfm.comp (hH j)).aestronglyMeasurable ‖f‖ (.of_forall fun z => f.norm_coe_le_norm _)
  have i2 : Integrable (fun z => f (F (W j z))) (ν j) :=
    .of_bound (hfm.comp (hF.comp (hW j))).aestronglyMeasurable ‖f‖
      (.of_forall fun z => f.norm_coe_le_norm _)
  change ∫ z, (f (H j z) - f (F (W j z))) ∂ν j + _ = _
  rw [integral_sub i1 i2, sub_add_cancel]

#print axioms law_of_readings
end CriticalFK.P1192
