import CriticalFK.P564Cov

/-! From fresh tapes to a joint limit law, and the vanishing covariance with the kept tapes.
Everything here is about abstract sequences of probability laws. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction ENNReal
namespace CriticalFK.P564

/-- One size after the other: kept tapes w, entry data h, private tapes v of the entries,
scaled entry data sc, canonical trees tr and actual trees t. -/
structure Layers (Z W H V X E : Type*) [MeasurableSpace Z] [MeasurableSpace W]
    [MeasurableSpace H] [MeasurableSpace V] [MeasurableSpace X] [MeasurableSpace E] where
  ν : ℕ → Measure Z
  w : ℕ → Z → W
  h : ℕ → Z → H
  v : ℕ → Z → ℕ → V
  sc : ℕ → H → X
  tr : ℕ → ℕ → V × H → E
  t : ℕ → Z → ℕ → E
  κ : Measure W
  fr : (I : Finset ℕ) → H → Measure (I → V)
  prob : ∀ j, IsProbabilityMeasure (ν j)
  kept : IsProbabilityMeasure κ
  entry : ∀ I e, IsProbabilityMeasure (fr I e)
  hw : ∀ j, Measurable (w j)
  hh : ∀ j, Measurable (h j)
  hv : ∀ j, Measurable (v j)
  hsc : ∀ j, Measurable (sc j)
  htr : ∀ j i, Measurable (tr j i)
  ht : ∀ j, Measurable (t j)
  same : ∀ i, Tendsto (fun j => ν j {z | t j z i ≠ tr j i (v j z i,h j z)}) atTop (𝓝 0)
  fresh : ∀ (I : Finset ℕ) (Φ : ℕ → W × H × (I → V) → ℝ) (B : ℝ), (∀ j, Measurable (Φ j)) →
    (∀ j e, |Φ j e| ≤ B) → Tendsto (fun j =>
      ∫ z, Φ j (w j z,h j z,fun i => v j z i) ∂ν j -
        ∫ z, (∫ w', ∫ v', Φ j (w',h j z,v') ∂fr I (h j z) ∂κ) ∂ν j) atTop (𝓝 0)

namespace Layers
variable {Z W H V X E : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  [MeasurableSpace H] [MeasurableSpace V] [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace E] [MeasurableSpace E] (L : Layers Z W H V X E)

/-- Entry data and actual trees. -/
def read (j : ℕ) (z : Z) : X × (ℕ → E) := (L.sc j (L.h j z),L.t j z)

/-- The canonical average of a test, given the entry data. -/
def canon (I : Finset ℕ) (f : X × (I → E) → ℝ) (j : ℕ) (h : H) : ℝ :=
  ∫ v', f (L.sc j h,fun i => L.tr j i (v' i,h)) ∂L.fr I h

omit [TopologicalSpace X] [TopologicalSpace E] in
theorem read_measurable (j : ℕ) : Measurable (L.read j) :=
  ((L.hsc j).comp (L.hh j)).prodMk (L.ht j)

variable [PseudoMetrizableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [SecondCountableTopology E] [PseudoMetrizableSpace E] [BorelSpace E]

/-- A weight of the kept tapes is averaged separately. -/
theorem weighted (I : Finset ℕ) (f : (X × (I → E)) →ᵇ ℝ) (φ : ℕ → W → ℝ) {C : ℝ}
    (hφ : ∀ j, Measurable (φ j)) (hC : ∀ j w, |φ j w| ≤ C) :
    Tendsto (fun j => ∫ z, φ j (L.w j z) * f (cut I (L.read j z)) ∂L.ν j -
      (∫ w', φ j w' ∂L.κ) * ∫ z, L.canon I f j (L.h j z) ∂L.ν j) atTop (𝓝 0) := by
  have hp := L.prob
  let g : (j : ℕ) → H × (I → V) → ℝ := fun j e =>
    f (L.sc j e.1,fun i => L.tr j i (e.2 i,e.1))
  have hg : ∀ j, Measurable (g j) := fun j => f.continuous.measurable.comp
    (((L.hsc j).comp measurable_fst).prodMk (measurable_pi_iff.2 fun i =>
      (L.htr j i).comp (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)))
  have hgb : ∀ j e, |g j e| ≤ ‖f‖ := fun j e => f.norm_coe_le_norm _
  have hfb : ∀ e, |f e| ≤ ‖f‖ := fun e => f.norm_coe_le_norm _
  let Φ : ℕ → W × H × (I → V) → ℝ := fun j e => φ j e.1 * g j e.2
  have hΦ : ∀ j, Measurable (Φ j) := fun j =>
    ((hφ j).comp measurable_fst).mul ((hg j).comp measurable_snd)
  have hΦb : ∀ j e, |Φ j e| ≤ |C| * ‖f‖ := fun j e => by
    rw [abs_mul]
    exact mul_le_mul ((hC j _).trans (le_abs_self C)) (hgb j _) (abs_nonneg _) (abs_nonneg _)
  have h1 := L.fresh I Φ _ hΦ hΦb
  have e2 : ∀ j, ∫ z, (∫ w', ∫ v', Φ j (w',L.h j z,v') ∂L.fr I (L.h j z) ∂L.κ) ∂L.ν j =
      (∫ w', φ j w' ∂L.κ) * ∫ z, L.canon I f j (L.h j z) ∂L.ν j := by
    intro j
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [Φ, integral_const_mul, integral_mul_const]
    rfl
  -- the trees are replaced by the canonical ones
  let bad : ℕ → Set Z := fun j => ⋃ i ∈ I, {z | L.t j z i ≠ L.tr j i (L.v j z i,L.h j z)}
  have hbad : Tendsto (fun j => L.ν j (bad j)) atTop (𝓝 0) := by
    have hs : Tendsto (fun j => ∑ i ∈ I, L.ν j {z | L.t j z i ≠ L.tr j i (L.v j z i,L.h j z)})
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum I fun i _ => L.same i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
      fun j => measure_biUnion_finset_le _ _
  have hbadR : Tendsto (fun j => (2 * (|C| * ‖f‖)) * (L.ν j (bad j)).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hbad
    simpa using this.const_mul (2 * (|C| * ‖f‖))
  have hmz : ∀ j, Measurable fun z => (L.w j z,L.h j z,fun i : I => L.v j z i) := fun j =>
    (L.hw j).prodMk ((L.hh j).prodMk (measurable_pi_iff.2 fun i =>
      (measurable_pi_apply _).comp (L.hv j)))
  have hm1 : ∀ j, Measurable fun z => φ j (L.w j z) * f (cut I (L.read j z)) := fun j =>
    ((hφ j).comp (L.hw j)).mul
      (f.continuous.measurable.comp ((measurable_cut I).comp (L.read_measurable j)))
  have h3 : Tendsto (fun j => ∫ z, φ j (L.w j z) * f (cut I (L.read j z)) ∂L.ν j -
      ∫ z, Φ j (L.w j z,L.h j z,fun i => L.v j z i) ∂L.ν j) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) hbadR
    have b1 : ∀ z, |φ j (L.w j z) * f (cut I (L.read j z))| ≤ |C| * ‖f‖ := fun z => by
      rw [abs_mul]
      exact mul_le_mul ((hC j _).trans (le_abs_self C)) (hfb _) (abs_nonneg _) (abs_nonneg _)
    have i1 : Integrable (fun z => φ j (L.w j z) * f (cut I (L.read j z))) (L.ν j) :=
      .of_bound (hm1 j).aestronglyMeasurable _ (.of_forall b1)
    have i2 : Integrable (fun z => Φ j (L.w j z,L.h j z,fun i => L.v j z i)) (L.ν j) :=
      .of_bound ((hΦ j).comp (hmz j)).aestronglyMeasurable _ (.of_forall fun z => hΦb j _)
    rw [← integral_sub i1 i2]
    let S := toMeasurable (L.ν j) (bad j)
    have hS : L.ν j S = L.ν j (bad j) := measure_toMeasurable _
    have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
    have hc : (2 * (|C| * ‖f‖)) * (L.ν j (bad j)).toReal =
        ∫ z, S.indicator (fun _ => 2 * (|C| * ‖f‖)) z ∂L.ν j := by
      rw [integral_indicator_const _ hSm, measureReal_def, hS, smul_eq_mul, mul_comm]
    rw [hc]
    refine norm_integral_le_of_norm_le ((integrable_const _).indicator hSm)
      (.of_forall fun z => ?_)
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      refine (norm_sub_le _ _).trans ?_
      have := add_le_add (b1 z) (hΦb j (L.w j z,L.h j z,fun i => L.v j z i))
      rw [two_mul]
      exact this
    · rw [indicator_of_notMem hz]
      have hz' : ∀ i ∈ I, L.t j z i = L.tr j i (L.v j z i,L.h j z) := by
        intro i hi
        by_contra hne
        exact hz (subset_toMeasurable _ _ (mem_iUnion₂.2 ⟨i,hi,hne⟩))
      have : cut I (L.read j z) = (L.sc j (L.h j z),fun i : I =>
          L.tr j i (L.v j z i,L.h j z)) :=
        Prod.ext rfl (funext fun i => hz' i i.2)
      simp only [Φ, g, this, sub_self, norm_zero, le_refl]
  have h4 := h3.add h1
  rw [add_zero] at h4
  refine h4.congr fun j => ?_
  rw [e2]
  ring

/-- The joint limit law of entry data and trees. -/
theorem limit {q : Measure X} [IsProbabilityMeasure q] (Θ : Kernel X (ℕ → E)) [IsMarkovKernel Θ]
    (hq : ∀ f : X →ᵇ ℝ, Tendsto (fun j => ∫ z, f (L.sc j (L.h j z)) ∂L.ν j) atTop (𝓝 (∫ x, f x ∂q)))
    (hreg : ∀ (I : Finset ℕ) (f : (X × (I → E)) →ᵇ ℝ),
      ∀ᵐ x ∂q, ContinuousAt (fun x => ∫ t, f (cut I (x,t)) ∂Θ x) x)
    (hΘ : ∀ (I : Finset ℕ) (f : (X × (I → E)) →ᵇ ℝ), Tendsto (fun j =>
      ∫ z, L.canon I f j (L.h j z) ∂L.ν j -
        ∫ z, (∫ t, f (cut I (L.sc j (L.h j z),t)) ∂Θ (L.sc j (L.h j z))) ∂L.ν j) atTop (𝓝 0))
    (f : (X × (ℕ → E)) →ᵇ ℝ) :
    Tendsto (fun j => ∫ z, f (L.read j z) ∂L.ν j) atTop (𝓝 (∫ e, f e ∂(q ⊗ₘ Θ))) := by
  have hp := L.prob
  have hκ := L.kept
  have hr := L.read_measurable
  have e : ∀ (j) (u : (X × (ℕ → E)) → ℝ), Measurable u →
      ∫ e, u e ∂(L.ν j).map (L.read j) = ∫ z, u (L.read j z) ∂L.ν j := fun j u hu =>
    integral_map (hr j).aemeasurable hu.aestronglyMeasurable
  have hprob : ∀ j, IsProbabilityMeasure ((L.ν j).map (L.read j)) := fun j =>
    ⟨by rw [Measure.map_apply (hr j) .univ, preimage_univ]; exact measure_univ⟩
  have := weak_of_layers hprob Θ (q := q) (fun f => ?_) hreg (fun I f => ?_) f
  · simpa only [e _ _ f.continuous.measurable] using this
  · have hm : Measurable fun z : X × (ℕ → E) => f z.1 := f.continuous.measurable.comp measurable_fst
    simp only [e _ _ hm]
    exact hq f
  · have hfc : Measurable fun z : X × (ℕ → E) => f (cut I z) :=
      f.continuous.measurable.comp (measurable_cut I)
    have hg : Measurable fun x : X => ∫ t, f (cut I (x,t)) ∂Θ x :=
      (hfc.stronglyMeasurable.integral_kernel_prod_right').measurable
    have hgb : ∀ x : X, ‖∫ t, f (cut I (x,t)) ∂Θ x‖ ≤ ‖f‖ := fun x => by
      refine (norm_integral_le_of_norm_le_const
        (.of_forall fun t => f.norm_coe_le_norm _)).trans ?_
      simp
    have hm : Measurable fun z : X × (ℕ → E) => f (cut I z) - ∫ t, f (cut I (z.1,t)) ∂Θ z.1 :=
      hfc.sub (hg.comp measurable_fst)
    simp only [e _ _ hm]
    have h1 := L.weighted I f (fun _ _ => 1) (C := 1) (fun _ => measurable_const) (by simp)
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    have h2 := h1.add (hΘ I f)
    rw [add_zero] at h2
    refine h2.congr fun j => ?_
    have i1 : Integrable (fun z => f (cut I (L.read j z))) (L.ν j) :=
      .of_bound (hfc.comp (hr j)).aestronglyMeasurable ‖f‖ (.of_forall fun z => f.norm_coe_le_norm _)
    have i2 : Integrable (fun z => ∫ t, f (cut I ((L.read j z).1,t)) ∂Θ (L.read j z).1) (L.ν j) :=
      .of_bound ((hg.comp measurable_fst).comp (hr j)).aestronglyMeasurable ‖f‖
        (.of_forall fun z => hgb _)
    rw [integral_sub i1 i2]
    simp only [read]
    ring

/-- The kept tapes are asymptotically independent of entry data and trees. -/
theorem uncorrelated {ρ : Measure (X × (ℕ → E))} (hρ : IsProbabilityMeasure ρ)
    (hlim : ∀ f : (X × (ℕ → E)) →ᵇ ℝ,
      Tendsto (fun j => ∫ z, f (L.read j z) ∂L.ν j) atTop (𝓝 (∫ e, f e ∂ρ)))
    (φ : ℕ → W → ℝ) {C : ℝ} (hφ : ∀ j, Measurable (φ j)) (hC : ∀ j w, |φ j w| ≤ C)
    (f : (X × (ℕ → E)) →ᵇ ℝ) :
    Tendsto (fun j => ∫ z, φ j (L.w j z) * f (L.read j z) ∂L.ν j -
      (∫ z, φ j (L.w j z) ∂L.ν j) * ∫ z, f (L.read j z) ∂L.ν j) atTop (𝓝 0) := by
  have hp := L.prob
  refine cov_of_cylinders L.prob L.read_measurable (fun j => (hφ j).comp (L.hw j))
    (fun j z => hC j _) hρ hlim (fun I f => ?_) f
  have h1 := L.weighted I f φ hφ hC
  have h2 := L.weighted I f (fun _ _ => 1) (C := 1) (fun _ => measurable_const) (by simp)
  have h3 := L.weighted I (BoundedContinuousFunction.const _ 1) φ hφ hC
  have e3 : ∀ j (h : H), L.canon I (BoundedContinuousFunction.const _ (1:ℝ)) j h = 1 :=
    fun j h => by have := L.entry I h; simp [canon]
  have hκ := L.kept
  have h2' : Tendsto (fun j => ∫ z, f (cut I (L.read j z)) ∂L.ν j -
      ∫ z, L.canon I f j (L.h j z) ∂L.ν j) atTop (𝓝 0) := by
    simpa only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] using h2
  have h3' : Tendsto (fun j => ∫ z, φ j (L.w j z) ∂L.ν j - ∫ w', φ j w' ∂L.κ) atTop (𝓝 0) := by
    refine h3.congr fun j => ?_
    have a1 : ∫ z, L.canon I (BoundedContinuousFunction.const _ (1:ℝ)) j (L.h j z) ∂L.ν j = 1 := by
      simp only [e3, integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [a1, mul_one]
    simp only [BoundedContinuousFunction.const_apply, mul_one]
  have hc : ∀ j, |∫ w', φ j w' ∂L.κ| ≤ |C| := fun j => by
    refine (norm_integral_le_of_norm_le_const (f := φ j) (C := |C|)
      (.of_forall fun w => (hC j w).trans (le_abs_self C))).trans ?_
    simp
  have hb : ∀ j, |∫ z, f (cut I (L.read j z)) ∂L.ν j| ≤ ‖f‖ := fun j => by
    refine (norm_integral_le_of_norm_le_const (.of_forall fun z => f.norm_coe_le_norm _)).trans ?_
    simp
  have t2 := bdd_le_mul_tendsto_zero' |C| (.of_forall hc) h2'
  have t3 := bdd_le_mul_tendsto_zero' ‖f‖ (.of_forall hb) h3'
  have t := (h1.sub t2).sub t3
  simp only [sub_zero] at t
  refine t.congr fun j => ?_
  simp only [Function.comp_apply]
  ring

end Layers
end CriticalFK.P564
