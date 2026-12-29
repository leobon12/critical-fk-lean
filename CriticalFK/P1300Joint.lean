import CriticalFK.P1300Weak

/-! P1300, the model-independent half, part three: joint convergence of the macro coordinates
and the clipped weights, by the open-set form of the portmanteau theorem. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P1300

variable {E M : Type} [MeasurableSpace E] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [HasOuterApproxClosed M] [SecondCountableTopology M]
  {A R : ℕ → Measure E} {π : E → M} {g : M → ℝ} {U : Set M} {A₀ R₀ : Measure M}

/-- The clipped weight of the comparison record. -/
def clip (m : ℕ) (r : ℝ≥0∞) : ℝ := (min r ((m : ℝ≥0∞) + 1)).toReal

theorem measurable_clip (m : ℕ) : Measurable (clip m) :=
  (measurable_id.min measurable_const).ennreal_toReal

theorem clip_eq {m : ℕ} {r : ℝ≥0∞} (hr : r ≠ ⊤) : clip m r = min r.toReal ((m : ℝ) + 1) := by
  rw [clip, ENNReal.toReal_min hr (by finiteness)]
  simp [ENNReal.toReal_add]

/-- Markov's inequality for the L1 distance. -/
theorem bad_tendsto [∀ j, IsFiniteMeasure (A j)] [∀ j, IsFiniteMeasure (R j)]
    (hπ : Measurable π) (hg : Measurable g) {V : Set M} (hV : IsOpen V)
    {C : ℝ} (hC : ∀ s ∈ V, |g s| ≤ C) (h : CloseOn A R π g V) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => R j {e | π e ∈ V ∧ ε ≤ |((A j).rnDeriv (R j) e).toReal - g (π e)|}) atTop
      (𝓝 0) := by
  have h1 := (l1_tendsto hπ hg hV hC h).const_mul ε⁻¹
  rw [mul_zero] at h1
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun j => ?_
  let f := fun e => |((A j).rnDeriv (R j) e).toReal - g (π e)|
  have hi : IntegrableOn f (π ⁻¹' V) (R j) :=
    (Measure.integrable_toReal_rnDeriv.integrableOn.sub (integrableOn_pull hπ hg hV hC j)).abs
  have hfm : Measurable f :=
    continuous_abs.measurable.comp
      ((Measure.measurable_rnDeriv (A j) (R j)).ennreal_toReal.sub (hg.comp hπ))
  have h3 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun e => abs_nonneg _) hi ε
  have h4 : (R j).restrict (π ⁻¹' V) {e | ε ≤ f e} = R j {e | π e ∈ V ∧ ε ≤ f e} := by
    rw [Measure.restrict_apply (measurableSet_le measurable_const hfm)]
    congr 1
    ext e
    exact and_comm
  rw [measureReal_def, h4] at h3
  change R j {e | π e ∈ V ∧ ε ≤ f e} ≤ ENNReal.ofReal (ε⁻¹ * ∫ e in π ⁻¹' V, f e ∂R j)
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (mul_nonneg (inv_nonneg.2 hε.le) (integral_nonneg fun e => abs_nonneg _))]
  rw [← div_eq_inv_mul, le_div_iff₀ hε, mul_comm]
  exact h3

/-- GRAPH LIMIT. Locally in U the actual laws have the continuous density g over the reference
laws, up to a vanishing total variation error, and U carries the macro reference limit. Then the
clipped weights converge jointly with the macro coordinates to the clipped derivative. -/
theorem graph_limit [∀ j, IsFiniteMeasure (A j)] [∀ j, IsProbabilityMeasure (R j)]
    (hπ : Measurable π) (hg : Measurable g) (hg0 : ∀ s, 0 ≤ g s)
    (hU : IsOpen U) (hgc : ContinuousOn g U)
    (hloc : ∀ s ∈ U, ∃ V, IsOpen V ∧ s ∈ V ∧ CloseOn A R π g V)
    (hA : S03.WeakLimit (fun j => (A j).map π) A₀) [IsProbabilityMeasure R₀]
    (hR : S03.WeakLimit (fun j => (R j).map π) R₀) (hRU : R₀ Uᶜ = 0) (m : ℕ) :
    S03.WeakLimit (fun j => (R j).map fun e => (π e, clip m ((A j).rnDeriv (R j) e)))
      (R₀.map fun s => (s, clip m (A₀.rnDeriv R₀ s))) := by
  let h : M → M × ℝ := fun s => (s, min (g s) ((m : ℝ) + 1))
  let X : ℕ → E → M × ℝ := fun j e => (π e, clip m ((A j).rnDeriv (R j) e))
  have hXm : ∀ j, Measurable (X j) := fun j =>
    hπ.prodMk ((measurable_clip m).comp (Measure.measurable_rnDeriv _ _))
  have hhm : Measurable h := measurable_id.prodMk (hg.min measurable_const)
  have hhc : ContinuousOn h U := continuousOn_id.prodMk
    ((continuous_id.min continuous_const).comp_continuousOn hgc)
  have hlim : (R₀.map fun s => (s, clip m (A₀.rnDeriv R₀ s))) = R₀.map h := by
    refine Measure.map_congr ?_
    filter_upwards [density_eq hπ hg hg0 hU hgc hloc hA hR hRU] with s hs
    rw [← hs, clip_eq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hg0 s)]
  rw [hlim]
  have pX : ∀ j, IsProbabilityMeasure ((R j).map (X j)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hXm j).aemeasurable).2 inferInstance
  have pπ : ∀ j, IsProbabilityMeasure ((R j).map π) := fun j =>
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  have ph : IsProbabilityMeasure (R₀.map h) :=
    (Measure.isProbabilityMeasure_map_iff hhm.aemeasurable).2 inferInstance
  let q : ℕ → ProbabilityMeasure M := fun j => ⟨(R j).map π, pπ j⟩
  let q₀ : ProbabilityMeasure M := ⟨R₀, inferInstance⟩
  have hq : Tendsto q atTop (𝓝 q₀) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => hR.2.2 f
  let Q : ℕ → ProbabilityMeasure (M × ℝ) := fun j => ⟨(R j).map (X j), pX j⟩
  let Q₀ : ProbabilityMeasure (M × ℝ) := ⟨R₀.map h, ph⟩
  suffices hs : Tendsto Q atTop (𝓝 Q₀) from
    ⟨fun j => inferInstance, inferInstance, fun f =>
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hs f⟩
  refine tendsto_of_forall_isOpen_le_liminf_nat' fun O hO => ?_
  change R₀.map h O ≤ liminf (fun j => (R j).map (X j) O) atTop
  rw [Measure.map_apply hhm hO.measurableSet]
  simp only [Measure.map_apply (hXm _) hO.measurableSet]
  have hS : IsOpen (U ∩ h ⁻¹' O) := hhc.isOpen_inter_preimage hU hO
  -- one open set around each point of U on which g is close and the graph stays in O
  have hpt : ∀ s ∈ U ∩ h ⁻¹' O, ∃ V, IsOpen V ∧ s ∈ V ∧ (∃ C, ∀ r ∈ V, |g r| ≤ C) ∧
      CloseOn A R π g V ∧ ∃ ε > 0, ∀ r ∈ V, ∀ y : ℝ, |y - g r| < ε →
        (r, min y ((m : ℝ) + 1)) ∈ O := by
    rintro s ⟨hsU, hsO⟩
    have hc : ContinuousAt (fun p : M × ℝ => (p.1, min p.2 ((m : ℝ) + 1))) (s, g s) := by fun_prop
    have hn := hc (hO.mem_nhds hsO)
    rw [mem_map, nhds_prod_eq] at hn
    obtain ⟨W, hW, T, hT, hWT⟩ := mem_prod_iff.1 hn
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hT
    have hgn : {r | |g r - g s| < δ / 2} ∈ 𝓝 s :=
      Metric.tendsto_nhds.1 (hgc.continuousAt (hU.mem_nhds hsU)) (δ / 2) (half_pos hδ)
    obtain ⟨W', hW', hWo, hsW⟩ := mem_nhds_iff.1 (inter_mem hW hgn)
    obtain ⟨V, hVo, hsV, hVs, hVb, hVc⟩ := good_nhd hgc hU hloc hWo hsU hsW
    refine ⟨V, hVo, hsV, ⟨_, hVb⟩, hVc, δ / 2, half_pos hδ, fun r hr y hy => ?_⟩
    have hr' := hW' (hVs hr).2
    refine hWT (mk_mem_prod hr'.1 (hball ?_))
    rw [Metric.mem_ball, Real.dist_eq]
    have h2 : |g r - g s| < δ / 2 := hr'.2
    calc |y - g s| ≤ |y - g r| + |g r - g s| := abs_sub_le _ _ _
      _ < δ := by linarith
  choose! V hVo hsV hVb hVc ε hε hVε using hpt
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun s : ↥(U ∩ h ⁻¹' O) => V s) fun s => hVo s s.2
  have hTcount : Countable T := hTc.to_subtype
  have hcov : U ∩ h ⁻¹' O ⊆ ⋃ t : T, V (t : ↥(U ∩ h ⁻¹' O)) := by
    rw [← biUnion_eq_iUnion T fun s _ => V (s : M), hT]
    exact fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, hsV s hs⟩
  have hmass : R₀ (h ⁻¹' O) ≤ R₀ (⋃ t : T, V (t : ↥(U ∩ h ⁻¹' O))) := by
    calc R₀ (h ⁻¹' O) ≤ R₀ ((U ∩ h ⁻¹' O) ∪ Uᶜ) := measure_mono fun s hs => by
          by_cases hU' : s ∈ U
          · exact .inl ⟨hU', hs⟩
          · exact .inr hU'
      _ ≤ R₀ (U ∩ h ⁻¹' O) + R₀ Uᶜ := measure_union_le _ _
      _ = R₀ (U ∩ h ⁻¹' O) := by rw [hRU, add_zero]
      _ ≤ _ := measure_mono hcov
  refine hmass.trans ?_
  have hmono : Monotone fun F : Finset T => ⋃ t ∈ F, V (t : ↥(U ∩ h ⁻¹' O)) := fun F G hFG =>
    biUnion_subset_biUnion_left hFG
  rw [iUnion_eq_iUnion_finset, hmono.measure_iUnion]
  refine iSup_le fun F => ?_
  let bad : T → ℕ → Set E := fun t j =>
    {e | π e ∈ V (t : ↥(U ∩ h ⁻¹' O)) ∧
      ε (t : ↥(U ∩ h ⁻¹' O)) ≤ |((A j).rnDeriv (R j) e).toReal - g (π e)|}
  have hbad : Tendsto (fun j => ∑ t ∈ F, R j (bad t j)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := F)]
    refine tendsto_finset_sum _ fun t _ => ?_
    obtain ⟨C, hC⟩ := hVb _ (t : ↥(U ∩ h ⁻¹' O)).2
    exact bad_tendsto hπ hg (hVo _ (t : ↥(U ∩ h ⁻¹' O)).2) hC (hVc _ (t : ↥(U ∩ h ⁻¹' O)).2)
      (hε _ (t : ↥(U ∩ h ⁻¹' O)).2)
  have hopen : IsOpen (⋃ t ∈ F, V (t : ↥(U ∩ h ⁻¹' O))) :=
    isOpen_biUnion fun t _ => hVo _ (t : ↥(U ∩ h ⁻¹' O)).2
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hq hopen).trans ?_
  rw [← ENNReal.liminf_add_of_right_tendsto_zero hbad fun j => R j (X j ⁻¹' O)]
  refine liminf_le_liminf (.of_forall fun j => ?_)
  change (R j).map π _ ≤ R j (X j ⁻¹' O) + ∑ t ∈ F, R j (bad t j)
  rw [Measure.map_apply hπ hopen.measurableSet]
  have hsub : π ⁻¹' (⋃ t ∈ F, V (t : ↥(U ∩ h ⁻¹' O))) ≤ᵐ[R j]
      (X j ⁻¹' O ∪ ⋃ t ∈ F, bad t j : Set E) := by
    filter_upwards [Measure.rnDeriv_ne_top (A j) (R j)] with e he hm
    obtain ⟨t, htF, htV⟩ := mem_iUnion₂.1 hm
    by_cases hb : ε (t : ↥(U ∩ h ⁻¹' O)) ≤ |((A j).rnDeriv (R j) e).toReal - g (π e)|
    · exact .inr (mem_iUnion₂.2 ⟨t, htF, htV, hb⟩)
    · refine .inl ?_
      change (π e, clip m ((A j).rnDeriv (R j) e)) ∈ O
      rw [clip_eq he]
      exact hVε _ (t : ↥(U ∩ h ⁻¹' O)).2 _ htV _ (not_le.1 hb)
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_biUnion_finset_le _ _)))

#print axioms graph_limit
end CriticalFK.P1300
