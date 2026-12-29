import CriticalFK.P494Couple

/-! P660: couplings are glued: couple the indices, then the samples given the indices. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P660
open P191

/-- **Gluing of couplings.** -/
theorem glue_coupled {I S E F : Type} [MeasurableSpace I] [Countable I] [DiscreteMeasurableSpace I] [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F] [StandardBorelSpace F]
    {ι : Measure I} {σ : Measure S} {p₀ : I → S → Prop} {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) (h0 : CoupledUpTo ε₁ ι σ p₀)
    {D : I → Measure E} (hD : ∀ i, IsProbabilityMeasure (D i)) {N : Measure F} [IsProbabilityMeasure N] {q : I → E → F → Prop}
    (h : ∀ i, (∃ s, p₀ i s) → CoupledUpTo ε₂ (D i) N (q i)) :
    CoupledUpTo (ε₁ + ε₂) (ι.bind D) (σ.prod N) (fun x y => ∃ i, p₀ i y.1 ∧ q i x y.2) := by
  obtain ⟨Q₀, i0, a1, a2, a3⟩ := h0
  have hC : ∀ i, ∃ C : Measure (E × F), IsProbabilityMeasure C ∧ C.map Prod.fst = D i ∧ C.map Prod.snd = N ∧
      ((∃ s, p₀ i s) → C {z | ¬ q i z.1 z.2} ≤ ENNReal.ofReal ε₂) := by
    intro i
    by_cases hi : ∃ s, p₀ i s
    · obtain ⟨C, c1, c2, c3, c4⟩ := h i hi
      exact ⟨C, c1, c2, c3, fun _ => c4⟩
    · have := hD i
      exact ⟨(D i).prod N, inferInstance, by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod], fun h => absurd h hi⟩
  choose C c1 c2 c3 c4 using hC
  let κ : Kernel (I × S) (E × F) := (⟨C, .of_discrete⟩ : Kernel I (E × F)).comap Prod.fst measurable_fst
  have hκ : IsMarkovKernel κ := ⟨fun x => c1 x.1⟩
  have hκa : ∀ x, κ x = C x.1 := fun _ => rfl
  let f : (I × S) × (E × F) → E × (S × F) := fun x => (x.2.1, (x.1.2, x.2.2))
  have hf : Measurable f := by fun_prop
  have hσ : IsProbabilityMeasure σ := by rw [← a2]; exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  refine ⟨(Q₀ ⊗ₘ κ).map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · ext A hA
    rw [Measure.map_map measurable_fst hf, Measure.map_apply (measurable_fst.comp hf) hA,
      Measure.compProd_apply ((measurable_fst.comp hf) hA), Measure.bind_apply hA (Measurable.of_discrete).aemeasurable, ← a1,
      lintegral_map (Measurable.of_discrete) measurable_fst]
    refine lintegral_congr fun x => ?_
    rw [hκa, ← c2 x.1, Measure.map_apply measurable_fst hA]; rfl
  · ext A hA
    rw [Measure.map_map measurable_snd hf, Measure.map_apply (measurable_snd.comp hf) hA,
      Measure.compProd_apply ((measurable_snd.comp hf) hA), Measure.prod_apply hA, ← a2,
      lintegral_map (measurable_measure_prodMk_left hA) measurable_snd]
    refine lintegral_congr fun x => ?_
    rw [hκa, ← c3 x.1, Measure.map_apply measurable_snd (measurable_prodMk_left hA)]; rfl
  · let B₀ := toMeasurable Q₀ {z | ¬ p₀ z.1 z.2}
    let B : I → Set (E × F) := fun i => toMeasurable (C i) {z | ¬ q i z.1 z.2}
    have m1 : MeasurableSet {x : (I × S) × (E × F) | x.1 ∈ B₀} := measurable_fst (measurableSet_toMeasurable _ _)
    have m2 : MeasurableSet {x : (I × S) × (E × F) | x.2 ∈ B x.1.1} := by
      have : {x : (I × S) × (E × F) | x.2 ∈ B x.1.1} = ⋃ i, {x | x.1.1 = i} ∩ {x | x.2 ∈ B i} := by
        ext x; simp
      rw [this]
      exact .iUnion fun i => ((measurable_fst.comp measurable_fst) (measurableSet_singleton i)).inter
        (measurable_snd (measurableSet_toMeasurable _ _))
    have m3 : MeasurableSet {x : (I × S) × (E × F) | x.1 ∉ B₀ ∧ x.2 ∈ B x.1.1} := m1.compl.inter m2
    refine P494.push_bad hf (N := {x | x.1 ∈ B₀} ∪ {x | x.1 ∉ B₀ ∧ x.2 ∈ B x.1.1}) (m1.union m3) ?_ ?_
    · rw [ENNReal.ofReal_add h1 h2]
      refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
      · have : (Q₀ ⊗ₘ κ) {x | x.1 ∈ B₀} = Q₀ B₀ := by
          have h3 := congrArg (fun m => m B₀) (Measure.fst_compProd Q₀ κ)
          rw [Measure.fst_apply (measurableSet_toMeasurable _ _)] at h3
          exact h3
        rw [this, measure_toMeasurable]; exact a3
      · rw [Measure.compProd_apply m3]
        refine (lintegral_mono (g := fun _ => ENNReal.ofReal ε₂) fun x => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
        by_cases hx : x ∈ B₀
        · have : Prod.mk x ⁻¹' {x : (I × S) × (E × F) | x.1 ∉ B₀ ∧ x.2 ∈ B x.1.1} = ∅ := by
            ext y; simp [hx]
          rw [this, measure_empty]; exact zero_le
        · have hp : p₀ x.1 x.2 := by
            by_contra hn; exact hx (subset_toMeasurable _ _ hn)
          refine (measure_mono (t := B x.1) fun y hy => hy.2).trans ?_
          rw [hκa, measure_toMeasurable]; exact c4 x.1 ⟨_, hp⟩
    · refine Eventually.of_forall fun x hx => ?_
      simp only [mem_union, not_or, mem_ofPred_eq, not_and] at hx
      refine ⟨x.1.1, ?_, ?_⟩
      · by_contra hn; exact hx.1 (subset_toMeasurable _ _ hn)
      · by_contra hn; exact hx.2 hx.1 (subset_toMeasurable _ _ hn)

theorem CoupledUpTo.mono {E F : Type} [MeasurableSpace E] [MeasurableSpace F] {ε ε' : ℝ} (hε : ε ≤ ε') {μ : Measure E} {ν : Measure F}
    {p p' : E → F → Prop} (hp : ∀ x y, p x y → p' x y) (h : CoupledUpTo ε μ ν p) : CoupledUpTo ε' μ ν p' := by
  obtain ⟨Q, a1, a2, a3, a4⟩ := h
  have hs : {z : E × F | ¬ p' z.1 z.2} ⊆ {z | ¬ p z.1 z.2} := fun z hz h => hz (hp _ _ h)
  exact ⟨Q, a1, a2, a3, (measure_mono hs).trans (a4.trans (ENNReal.ofReal_le_ofReal hε))⟩

/-- One more common coordinate. -/
theorem common_coupled {I E F : Type} [MeasurableSpace I] [Countable I] [DiscreteMeasurableSpace I] [StandardBorelSpace I]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F] [StandardBorelSpace F] {ι : Measure I} [IsProbabilityMeasure ι]
    {M : Measure E} [IsProbabilityMeasure M] {N : Measure F} [IsProbabilityMeasure N] {ε : ℝ} (h1 : 0 ≤ ε) {q : E → F → Prop}
    (h : CoupledUpTo ε M N q) : CoupledUpTo ε (ι.prod M) (ι.prod N) (fun x y => x.1 = y.1 ∧ q x.2 y.2) := by
  have h0 : CoupledUpTo 0 ι ι (fun a b => a = b) := by
    refine ⟨ι.map fun a => (a, a), (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance, ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id
    · rw [Measure.map_apply (by fun_prop) (Set.to_countable _).measurableSet]; simp
  have h2 := glue_coupled le_rfl h1 h0 (D := fun i => (Measure.dirac i).prod M) (fun i => inferInstance) (N := N)
    (q := fun i x y => x.1 = i ∧ q x.2 y) fun i _ => ?_
  · have e : ι.bind (fun i => (Measure.dirac i).prod M) = ι.prod M := by
      ext A hA
      rw [Measure.bind_apply hA (Measurable.of_discrete).aemeasurable, Measure.prod_apply hA]
      refine lintegral_congr fun i => ?_
      rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hA]
    rw [e, zero_add] at h2
    exact CoupledUpTo.mono le_rfl (fun x y ⟨i, a, b, c⟩ => ⟨b.trans a, c⟩) h2
  · obtain ⟨Q, a1, a2, a3, a4⟩ := h
    have hg : Measurable fun z : E × F => ((i, z.1), z.2) := by fun_prop
    refine ⟨Q.map fun z => ((i, z.1), z.2), (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hg, Measure.dirac_prod, ← a2, Measure.map_map measurable_prodMk_left measurable_fst]; rfl
    · rw [Measure.map_map measurable_snd hg, ← a3]; rfl
    · refine P494.push_bad hg (N := toMeasurable Q {z | ¬ q z.1 z.2}) (measurableSet_toMeasurable _ _) (by rwa [measure_toMeasurable]) ?_
      refine Eventually.of_forall fun z hz => ⟨rfl, ?_⟩
      by_contra hn; exact hz (subset_toMeasurable _ _ hn)

/-- **Lift to a finer sample.** -/
theorem lift_coupled {V E F : Type} [MeasurableSpace V] [StandardBorelSpace V] [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace F] [StandardBorelSpace F] {Q : Measure V} [IsProbabilityMeasure Q] {g : V → E} (hg : Measurable g) {N : Measure F}
    {ε : ℝ} {p : E → F → Prop} (h : CoupledUpTo ε (Q.map g) N p) {L : V → Prop} (hL : ∀ᵐ v ∂Q, L v) :
    CoupledUpTo ε Q N (fun v y => p (g v) y ∧ L v) := by
  obtain ⟨R, a1, a2, a3, a4⟩ := h
  have hV : Nonempty V := nonempty_of_isProbabilityMeasure Q
  have hgv : Measurable fun v => (g v, v) := hg.prodMk measurable_id
  obtain ⟨R', b1, b2, b3⟩ := P494.attach (R := R) (f := Prod.fst) measurable_fst (M := Q.map fun v => (g v, v))
    (by rw [Measure.map_map measurable_fst hgv, a2]; exact le_rfl)
  have hR' : IsProbabilityMeasure R' := ⟨by rw [← P494.map_mass (f := Prod.fst) measurable_fst, b2, measure_univ]⟩
  have m1 : Measurable fun z : (E × F) × V => (z.1.1, z.2) := by fun_prop
  have m2 : Measurable fun z : (E × F) × V => (z.2, z.1.2) := by fun_prop
  have h3 : ∀ᵐ z ∂R', g z.2 = z.1.1 := by
    have mS : MeasurableSet {y : E × V | g y.2 = y.1} := measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst
    have h4 : ∀ᵐ y ∂Q.map (fun v => (g v, v)), g y.2 = y.1 := (ae_map_iff hgv.aemeasurable mS).2 (Eventually.of_forall fun v => rfl)
    exact ae_of_ae_map m1.aemeasurable ((Measure.absolutelyContinuous_of_le b3).ae_le h4)
  have h5 : R'.map Prod.snd = Q := by
    refine Measure.eq_of_le_of_isProbabilityMeasure ?_
    have := Measure.map_mono b3 measurable_snd
    rw [Measure.map_map measurable_snd m1, Measure.map_map measurable_snd hgv] at this
    exact this.trans_eq Measure.map_id
  refine ⟨R'.map fun z => (z.2, z.1.2), (Measure.isProbabilityMeasure_map_iff m2.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst m2]; exact h5
  · rw [Measure.map_map measurable_snd m2, ← a3, ← b2, Measure.map_map measurable_snd measurable_fst]; rfl
  · refine P494.push_bad m2 (N := Prod.fst ⁻¹' toMeasurable R {z | ¬ p z.1 z.2}) (measurable_fst (measurableSet_toMeasurable _ _)) ?_ ?_
    · rw [← Measure.map_apply measurable_fst (measurableSet_toMeasurable _ _), b2, measure_toMeasurable]; exact a4
    · have h6 : ∀ᵐ z ∂R', L z.2 := ae_of_ae_map measurable_snd.aemeasurable (by rw [h5]; exact hL)
      filter_upwards [h3, h6] with z h7 h8 h9
      refine ⟨?_, h8⟩
      rw [h7]
      by_contra hn; exact h9 (subset_toMeasurable _ _ hn)

end CriticalFK.P660
#print axioms CriticalFK.P660.lift_coupled
