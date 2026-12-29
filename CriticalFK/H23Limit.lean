import CriticalFK.H23Defs

/-! H23: the soft limit of partners which converge on all boxes is the written law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.H23
open S48 P534 P1637

variable {Z : Type} [MeasurableSpace Z]

theorem box_measurable (b : Bool) {A B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B) : MeasurableSet (box b A B) :=
  (measurable_fst (measurableSet_singleton b)).inter
    ((((measurable_pi_apply false).comp measurable_snd.snd) hA).inter (((measurable_pi_apply true).comp measurable_snd.snd) hB))

/-- A soft limit has the integrals of the boxes. -/
theorem soft_box {ν : ℕ → Measure (Core Z)} {ν' : Measure (Core Z)} (h : SoftTo ν ν') : BoxTo ν ν' := by
  intro b φ A B hA hB
  let f : Z → Bool × Bool := fun z => (decide (z ∈ A), decide (z ∈ B))
  have mf : Measurable f := (measurable_to_bool (by simpa [preimage] using hA)).prodMk (measurable_to_bool (by simpa [preimage] using hB))
  obtain ⟨Y, i1, i2, μ, q, q', a1, a2, a3, a4, a5⟩ := h (Bool × Bool) f mf
  have mb := box_measurable b hA hB
  have mφ : Measurable fun q : Core Z => (φ q.2.1 : ℝ≥0∞) := (φ.continuous.measurable.comp measurable_snd.fst).coe_nnreal_ennreal
  let F : Core Z → ℝ≥0∞ := (box b A B).indicator fun q => (φ q.2.1 : ℝ≥0∞)
  have mF : Measurable F := mφ.indicator mb
  have e : ∀ (ρ : Measure (Core Z)), ∫⁻ q in box b A B, φ q.2.1 ∂ρ = ∫⁻ q, F q ∂ρ := fun ρ => (lintegral_indicator mb _).symm
  simp only [e]
  rw [← a4, lintegral_map mF a3]
  have e2 : ∀ j, ∫⁻ q, F q ∂ν j = ∫⁻ y, F (q j y) ∂μ := fun j => by rw [← (a2 j).2, lintegral_map mF (a2 j).1]
  simp only [e2]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist φ 0 : ℝ≥0∞)) (fun j => mF.comp (a2 j).1) (fun j => ae_of_all _ fun y => ?_) (by simp) ?_
  · refine (indicator_le_self _ _ _).trans ?_
    exact ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound φ (q j y).2.1)
  · filter_upwards [a5] with y ⟨c1, c2, c3⟩
    have g : ∀ s, ∀ᶠ j in atTop, f ((q j y).2.2 s) = f ((q' y).2.2 s) := fun s => (c3 s).eventually (IsOpen.mem_nhds (isOpen_discrete {f ((q' y).2.2 s)}) rfl)
    have g2 : ∀ᶠ j in atTop, (q j y ∈ box b A B ↔ q' y ∈ box b A B) := by
      filter_upwards [c1, g false, g true] with j d1 d2 d3
      have k1 : ((q j y).2.2 false ∈ A ↔ (q' y).2.2 false ∈ A) := by simpa [f] using congrArg Prod.fst d2
      have k2 : ((q j y).2.2 true ∈ B ↔ (q' y).2.2 true ∈ B) := by simpa [f] using congrArg Prod.snd d3
      simp only [box, mem_ofPred_eq, d1, k1, k2]
    have g3 : Tendsto (fun j => (φ (q j y).2.1 : ℝ≥0∞)) atTop (𝓝 (φ (q' y).2.1 : ℝ≥0∞)) :=
      ENNReal.tendsto_coe.2 ((φ.continuous.tendsto _).comp c2)
    by_cases hy : q' y ∈ box b A B
    · simp only [F, indicator_of_mem hy]
      exact g3.congr' (g2.mono fun j hj => (indicator_of_mem (hj.2 hy) _).symm)
    · simp only [F, indicator_of_notMem hy]
      exact tendsto_const_nhds.congr' (g2.mono fun j hj => (indicator_of_notMem (fun k => hy (hj.1 k)) _).symm)

/-- The boxes determine a finite law. -/
theorem box_ext {μ ν : Measure (Core Z)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (b : Bool) (φ : BoundedContinuousFunction ℝ ℝ≥0) (A B : Set Z), MeasurableSet A → MeasurableSet B →
      ∫⁻ q in box b A B, φ q.2.1 ∂μ = ∫⁻ q in box b A B, φ q.2.1 ∂ν) : μ = ν := by
  have ml : Measurable fun q : Core Z => q.2.1 := measurable_snd.fst
  -- boxes with a Borel set for the length
  have h1 : ∀ (b : Bool) (I : Set ℝ) (A B : Set Z), MeasurableSet I → MeasurableSet A → MeasurableSet B →
      μ ((fun q : Core Z => q.2.1) ⁻¹' I ∩ box b A B) = ν ((fun q : Core Z => q.2.1) ⁻¹' I ∩ box b A B) := fun b I A B hI hA hB => by
    have e : (μ.restrict (box b A B)).map (fun q => q.2.1) = (ν.restrict (box b A B)).map fun q => q.2.1 := by
      refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun φ => ?_
      have mφ : Measurable fun t : ℝ => (φ t : ℝ≥0∞) := φ.continuous.measurable.coe_nnreal_ennreal
      rw [lintegral_map mφ ml, lintegral_map mφ ml]
      exact h b φ A B hA hB
    have := congrArg (fun m => m I) e
    simpa only [Measure.map_apply ml hI, Measure.restrict_apply (ml hI)] using this
  -- the two fans together
  have mz : Measurable fun q : Core Z => (q.2.2 false, q.2.2 true) :=
    ((measurable_pi_apply false).comp measurable_snd.snd).prodMk ((measurable_pi_apply true).comp measurable_snd.snd)
  have h2 : ∀ (b : Bool) (I : Set ℝ) (W : Set (Z × Z)), MeasurableSet I → MeasurableSet W →
      μ ({q | (q.2.2 false, q.2.2 true) ∈ W} ∩ {q | q.1 = b ∧ q.2.1 ∈ I}) = ν ({q | (q.2.2 false, q.2.2 true) ∈ W} ∩ {q | q.1 = b ∧ q.2.1 ∈ I}) := fun b I W hI hW => by
    have e : (μ.restrict {q | q.1 = b ∧ q.2.1 ∈ I}).map (fun q => (q.2.2 false, q.2.2 true)) =
        (ν.restrict {q | q.1 = b ∧ q.2.1 ∈ I}).map fun q => (q.2.2 false, q.2.2 true) := by
      refine Measure.ext_prod fun {A B} hA hB => ?_
      rw [Measure.map_apply mz (hA.prod hB), Measure.map_apply mz (hA.prod hB), Measure.restrict_apply (mz (hA.prod hB)), Measure.restrict_apply (mz (hA.prod hB))]
      have k : (fun q : Core Z => (q.2.2 false, q.2.2 true)) ⁻¹' (A ×ˢ B) ∩ {q | q.1 = b ∧ q.2.1 ∈ I} = (fun q : Core Z => q.2.1) ⁻¹' I ∩ box b A B := by
        ext q; simp only [box, mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq]; tauto
      rw [k]; exact h1 b I A B hI hA hB
    have := congrArg (fun m => m W) e
    simp only [Measure.map_apply mz hW, Measure.restrict_apply (mz hW)] at this
    exact this
  let E : Core Z ≃ᵐ Bool × ℝ × (Z × Z) :=
    { toFun := fun q => (q.1, q.2.1, (q.2.2 false, q.2.2 true))
      invFun := fun p => (p.1, p.2.1, putSide false p.2.2.1 p.2.2.2)
      left_inv := fun q => Prod.ext rfl (Prod.ext rfl (funext fun s => by cases s <;> rfl))
      right_inv := fun p => rfl
      measurable_toFun := measurable_fst.prodMk (measurable_snd.fst.prodMk mz)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.fst.prodMk ((putSide_measurable false).comp measurable_snd.snd)) }
  have hE : μ.map E = ν.map E := by
    have i1 : IsProbabilityMeasure (μ.map E) := (Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable).2 inferInstance
    have i2 : IsProbabilityMeasure (ν.map E) := (Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable).2 inferInstance
    refine Measure.ext_prod₃ fun {S I W} hS hI hW => ?_
    have mS := E.measurable (hS.prod (hI.prod hW))
    rw [Measure.map_apply E.measurable (hS.prod (hI.prod hW)), Measure.map_apply E.measurable (hS.prod (hI.prod hW))]
    have k : E ⁻¹' (S ×ˢ I ×ˢ W) = ⋃ b ∈ (Set.toFinite S).toFinset, ({q | (q.2.2 false, q.2.2 true) ∈ W} ∩ {q : Core Z | q.1 = b ∧ q.2.1 ∈ I}) := by
      ext q
      simp only [E, mem_preimage, MeasurableEquiv.coe_mk, mem_prod, mem_iUnion, Finite.mem_toFinset, mem_inter_iff, mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨q.1, a, c, rfl, b⟩
      · rintro ⟨b, a, c, rfl, d⟩; exact ⟨a, d, c⟩
    have mb : ∀ b ∈ (Set.toFinite S).toFinset, MeasurableSet ({q | (q.2.2 false, q.2.2 true) ∈ W} ∩ {q : Core Z | q.1 = b ∧ q.2.1 ∈ I}) := fun b _ =>
      (mz hW).inter ((measurable_fst (measurableSet_singleton b)).inter (measurable_snd.fst hI))
    have hd : PairwiseDisjoint (↑(Set.toFinite S).toFinset : Set Bool)
        fun b => ({q | (q.2.2 false, q.2.2 true) ∈ W} ∩ {q : Core Z | q.1 = b ∧ q.2.1 ∈ I}) := fun b _ b' _ hbb => by
      refine Set.disjoint_left.2 fun q h3 h4 => hbb (h3.2.1.symm.trans h4.2.1)
    rw [k, measure_biUnion_finset hd mb, measure_biUnion_finset hd mb]
    exact Finset.sum_congr rfl fun b _ => h2 b I W hI hW
  have := congrArg (Measure.map E.symm) hE
  simpa [Measure.map_map E.symm.measurable E.measurable] using this

/-- **The soft limit of partners which converge on all boxes is the written law.** -/
theorem soft_limit {ν : ℕ → Measure (Core Z)} {μ ν' : Measure (Core Z)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν'] (h : BoxTo ν μ)
    (h' : SoftTo ν ν') : ν' = μ :=
  box_ext fun b φ A B hA hB => tendsto_nhds_unique (soft_box h' b φ A B hA hB) (h b φ A B hA hB)

end CriticalFK.H23
