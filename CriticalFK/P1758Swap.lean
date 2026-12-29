import CriticalFK.P1758Pick

/-! P1758: a pool given by a density which averages to one over the hidden index is independent of what is seen. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758

variable {U X V K : Type*} [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace V]

/-- The pool with density D. -/
def poolKernel (π : Measure V) [SFinite π] (D : U → V → ℝ≥0∞) : Kernel U V := (Kernel.const U π).withDensity D

theorem pool_apply (π : Measure V) [SFinite π] {D : U → V → ℝ≥0∞} (hD : Measurable (Function.uncurry D)) (u : U) :
    poolKernel π D u = π.withDensity (D u) := by
  rw [poolKernel, Kernel.withDensity_apply _ hD, Kernel.const_apply]

theorem pool_markov (π : Measure V) [SFinite π] {D : U → V → ℝ≥0∞} (hD : Measurable (Function.uncurry D))
    (h1 : ∀ u, ∫⁻ v, D u v ∂π = 1) : IsMarkovKernel (poolKernel π D) :=
  ⟨fun u => ⟨by rw [pool_apply π hD, withDensity_apply _ .univ, Measure.restrict_univ, h1]⟩⟩

theorem pool_free (ν : Measure U) [IsProbabilityMeasure ν] (π : Measure V) [IsProbabilityMeasure π] {φ : U → X}
    (hφ : Measurable φ) {D : U → V → ℝ≥0∞} (hD : Measurable (Function.uncurry D)) (h1 : ∀ u, ∫⁻ v, D u v ∂π = 1)
    (h2 : ∀ᵐ v ∂π, ∀ A : Set X, MeasurableSet A → ∫⁻ u in φ ⁻¹' A, D u v ∂ν = ν (φ ⁻¹' A)) :
    (ν ⊗ₘ poolKernel π D).map (fun r => (φ r.1,r.2)) = (ν.map φ).prod π := by
  have := pool_markov π hD h1
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hφ.aemeasurable).2 inferInstance
  have hm : Measurable fun r : U × V => (φ r.1,r.2) := (hφ.comp measurable_fst).prodMk measurable_snd
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  have e : (fun r : U × V => (φ r.1,r.2)) ⁻¹' A ×ˢ B = (φ ⁻¹' A) ×ˢ B := by ext; simp
  rw [Measure.map_apply hm (hA.prod hB), e, Measure.compProd_apply_prod (hφ hA) hB, Measure.map_apply hφ hA]
  calc ∫⁻ u in φ ⁻¹' A, poolKernel π D u B ∂ν = ∫⁻ u in φ ⁻¹' A, ∫⁻ v in B, D u v ∂π ∂ν :=
        lintegral_congr fun u => by rw [pool_apply π hD, withDensity_apply _ hB]
    _ = ∫⁻ v in B, ∫⁻ u in φ ⁻¹' A, D u v ∂ν ∂π := lintegral_lintegral_swap hD.aemeasurable
    _ = ∫⁻ _ in B, ν (φ ⁻¹' A) ∂π := lintegral_congr_ae (ae_restrict_of_ae (h2.mono fun v hv => hv A hA))
    _ = _ := by rw [lintegral_const, Measure.restrict_apply .univ, univ_inter]

/-- One where no index is there, the value of the index otherwise. -/
def mix (R : K → Prop) (d : K → ℝ≥0∞) : ℝ≥0∞ := (if ∀ k, ¬ R k then 1 else 0) + ∑' k, if R k then d k else 0

theorem mix_none {R : K → Prop} (h : ∀ k, ¬ R k) (d : K → ℝ≥0∞) : mix R d = 1 := by
  simp [mix, h]

theorem mix_one {R : K → Prop} {k : K} (h : R k) (hu : ∀ l, R l → l = k) (d : K → ℝ≥0∞) : mix R d = d k := by
  rw [mix, ite_eq_right (fun hn => hn k h), zero_add, tsum_eq_single k, ite_eq_left h]
  exact fun l hl => ite_eq_right fun hh => hl (hu l hh)

theorem mix_measurable [Countable K] {Y : Type*} [MeasurableSpace Y] {R : Y → K → Prop} (hR : ∀ k, MeasurableSet {y | R y k})
    {d : Y → K → ℝ≥0∞} (hd : ∀ k, Measurable fun y => d y k) : Measurable fun y => mix (R y) (d y) := by
  have h : MeasurableSet {y | ∀ k, ¬ R y k} := by
    have : {y | ∀ k, ¬ R y k} = ⋂ k, {y | R y k}ᶜ := by ext; simp
    rw [this]; exact .iInter fun k => (hR k).compl
  exact (Measurable.ite h measurable_const measurable_const).add
    (Measurable.tsum fun k => Measurable.ite (hR k) (hd k) measurable_const)

/-- **The swap.** Seen: φ. Hidden: an index k with chance w k given φ. If the mean of the values d over the index is one,
the value of the hidden index has mean one. -/
theorem swap [Countable K] (ν : Measure U) [IsProbabilityMeasure ν] {φ : U → X} (hφ : Measurable φ) {R : U → K → Prop}
    (hR : ∀ k, MeasurableSet {u | R u k}) (hu : ∀ u k l, R u k → R u l → k = l) {w d : X → K → ℝ≥0∞}
    (hw : ∀ k, Measurable fun x => w x k) (hd : ∀ k, Measurable fun x => d x k)
    (hc : ∀ k (A : Set X), MeasurableSet A → ν (φ ⁻¹' A ∩ {u | R u k}) = ∫⁻ x in A, w x k ∂ν.map φ)
    (hs : ∀ᵐ x ∂ν.map φ, ∑' k, w x k * d x k = ∑' k, w x k) {A : Set X} (hA : MeasurableSet A) :
    ∫⁻ u in φ ⁻¹' A, mix (R u) (d (φ u)) ∂ν = ν (φ ⁻¹' A) := by
  have hN : MeasurableSet {u | ∀ k, ¬ R u k} := by
    have : {u | ∀ k, ¬ R u k} = ⋂ k, {u | R u k}ᶜ := by ext; simp
    rw [this]; exact .iInter fun k => (hR k).compl
  -- the law of φ on the index k
  have hl : ∀ k, (ν.restrict {u | R u k}).map φ = (ν.map φ).withDensity fun x => w x k := fun k => by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply hφ hB, Measure.restrict_apply (hφ hB), hc k B hB, withDensity_apply _ hB]
  have hk : ∀ k, ∀ f : X → ℝ≥0∞, Measurable f →
      ∫⁻ u in φ ⁻¹' A, (if R u k then f (φ u) else 0) ∂ν = ∫⁻ x in A, w x k * f x ∂ν.map φ := fun k f hf => by
    have e : ∫⁻ u in φ ⁻¹' A, (if R u k then f (φ u) else 0) ∂ν = ∫⁻ u in φ ⁻¹' A, f (φ u) ∂ν.restrict {u | R u k} := by
      rw [Measure.restrict_restrict (hφ hA), ← lintegral_indicator (hφ hA), ← lintegral_indicator ((hφ hA).inter (hR k))]
      refine lintegral_congr fun u => ?_
      by_cases h1 : φ u ∈ A <;> by_cases h2 : R u k <;> simp [indicator, h1, h2]
    rw [e, ← setLIntegral_map hA hf hφ, hl k, setLIntegral_withDensity_eq_setLIntegral_mul _ (hw k) hf hA]
    rfl
  have hsum : ∀ f : X → K → ℝ≥0∞, (∀ k, Measurable fun x => f x k) →
      ∫⁻ u in φ ⁻¹' A, mix (R u) (f (φ u)) ∂ν = ν (φ ⁻¹' A ∩ {u | ∀ k, ¬ R u k}) +
        ∫⁻ x in A, ∑' k, w x k * f x k ∂ν.map φ := fun f hf => by
    unfold mix
    rw [lintegral_add_left (Measurable.ite hN measurable_const measurable_const),
      lintegral_tsum (f := fun k u => if R u k then f (φ u) k else 0)
        fun k => (Measurable.ite (hR k) ((hf k).comp hφ) measurable_const).aemeasurable,
      lintegral_tsum (f := fun k x => w x k * f x k) fun k => ((hw k).mul (hf k)).aemeasurable]
    congr 1
    · rw [← lintegral_indicator (hφ hA), ← lintegral_indicator_one ((hφ hA).inter hN)]
      refine lintegral_congr fun u => ?_
      by_cases h1 : φ u ∈ A <;> by_cases h2 : ∀ k, ¬ R u k <;> simp [indicator, h1, h2]
    · exact tsum_congr fun k => hk k _ (hf k)
  rw [hsum d hd, lintegral_congr_ae (ae_restrict_of_ae hs)]
  have h1 := hsum (fun _ _ => 1) fun _ => measurable_const
  simp only [mul_one] at h1
  rw [← h1]
  calc _ = ∫⁻ _ in φ ⁻¹' A, 1 ∂ν := lintegral_congr fun u => by
        by_cases h : ∀ k, ¬ R u k
        · exact mix_none h _
        · push Not at h
          obtain ⟨k,hk⟩ := h
          exact mix_one hk (fun l hl => hu u l k hl hk) _
    _ = _ := by simp

end CriticalFK.P1758
