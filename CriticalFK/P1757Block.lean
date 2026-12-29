import CriticalFK.P1757Fibre
import CriticalFK.P1298Ratio
import CriticalFK.P1298Vanish

/-! P1757: limit law of the parameters of one reference block, then of all blocks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction Classical BigOperators
namespace CriticalFK.P1757
open I01 P1298

theorem map_prob {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A)
    [IsProbabilityMeasure μ] {f : A → B} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf .univ, preimage_univ, measure_univ]⟩

/-- **Image of a two-stage experiment.** -/
theorem stage_weak {T O X N Z : Type} [MeasurableSpace T] [Countable T] [MeasurableSingletonClass T]
    [MeasurableSpace O]
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace N] [PseudoMetrizableSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ℕ → Measure T) (hμ : ∀ j, IsProbabilityMeasure (μ j)) (ν : Measure X)
    (hν : IsProbabilityMeasure ν) (A : ℕ → Set T) (D : ℕ → T → ℝ) (Y : ℕ → T → X)
    (l : ℕ → T → Measure O) (hl : ∀ j t, IsProbabilityMeasure (l j t))
    (r : ℕ → O → N) (hr : ∀ j, Measurable (r j)) (κ : X → Measure N)
    (hκ : ∀ x, IsProbabilityMeasure (κ x))
    (hκc : ∀ (u : ℕ → X) (u₀ : X), Tendsto u atTop (𝓝 u₀) →
      S03.WeakLimit (fun j => κ (u j)) (κ u₀))
    (h : ∀ (φ : ℕ → ℕ) (t : ℕ → T) (x : X), Tendsto φ atTop atTop →
      (∀ k, t k ∈ A (φ k)) → Tendsto (fun k => D (φ k) (t k)) atTop (𝓝 0) →
      Tendsto (fun k => Y (φ k) (t k)) atTop (𝓝 x) →
      S03.WeakLimit (fun k => (l (φ k) (t k)).map (r (φ k))) (κ x))
    (hD : ∀ j t, 0 ≤ D j t) (hA : ∀ᶠ j in atTop, μ j (A j)ᶜ = 0)
    (hD0 : ∀ δ : ℝ, 0 < δ → Tendsto (fun j => μ j {t | δ ≤ D j t}) atTop (𝓝 0))
    (hw : S03.WeakLimit (fun j => (μ j).map (Y j)) ν) (ψ : X × N → Z) (hψ : Continuous ψ)
    (hψm : Measurable ψ) :
    ∃ R : Measure Z, IsProbabilityMeasure R ∧ S03.WeakLimit
      (fun j => (μ j ⊗ₘ S13.kernelOrZero (l j)).map fun z => ψ (Y j z.1, r j z.2)) R := by
  have hker : IsMarkovKernel (famKernel κ hκc) := ⟨hκ⟩
  have hlk : ∀ j, IsMarkovKernel (S13.kernelOrZero (l j)) := fun j =>
    S13.kernelOrZero_markov (l j) (measurable_of_countable _) (hl j)
  have hm : ∀ j, Measurable fun z : T × O => (Y j z.1, r j z.2) := fun j =>
    ((measurable_of_countable (Y j)).comp measurable_fst).prodMk ((hr j).comp measurable_snd)
  refine ⟨(ν ⊗ₘ famKernel κ hκc).map ψ, map_prob _ hψm,
    fun j => ?_, ?_, fun f => ?_⟩
  · infer_instance
  · infer_instance
  · let F : X × N →ᵇ ℝ := f.compContinuous ⟨ψ, hψ⟩
    have h1 := stage_limit μ hμ ν hν A D Y (fun j t => (l j t).map (r j))
      (fun j t => map_prob _ (hr j)) κ hκ hκc h hD hA hD0 hw F
    have hf : Measurable f := f.continuous.measurable
    rw [integral_map hψm.aemeasurable hf.aestronglyMeasurable]
    refine h1.congr fun j => ?_
    have hF : Measurable F := F.continuous.measurable
    refine Eq.trans ?_ (integral_map (hψm.comp (hm j)).aemeasurable hf.aestronglyMeasurable).symm
    have hi : Integrable (fun z : T × O => F (Y j z.1, r j z.2)) (μ j ⊗ₘ S13.kernelOrZero (l j)) :=
      Integrable.of_bound (hF.comp (hm j)).aestronglyMeasurable ‖F‖
        (ae_of_all _ fun z => F.norm_coe_le_norm _)
    refine Eq.trans ?_ (Measure.integral_compProd hi).symm
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change ∫ n, F (Y j t, n) ∂(l j t).map (r j) = ∫ o, F (Y j t, r j o) ∂S13.kernelOrZero (l j) t
    rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
    exact integral_map (f := fun n => F (Y j t, n)) (hr j).aemeasurable
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem entry_continuous {Y : Type} [TopologicalSpace Y] {d s t : ℕ} (f : Y → Fin d → ℝ)
    (g : Y → Fin s → ℝ) (h : Y → Fin t → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (i : ℕ) : Continuous fun y =>
      ((List.ofFn (f y) ++ List.ofFn (g y) ++ List.ofFn (h y))[i]?).getD 0 := by
  have hone : ∀ {n : ℕ} (u : Y → Fin n → ℝ), Continuous u → ∀ k : ℕ,
      Continuous fun y => ((List.ofFn (u y))[k]?).getD 0 := by
    intro n u hu k
    by_cases hk : k < n
    · simp only [List.getElem?_ofFn, hk, dite_true, Option.getD_some]
      exact (continuous_apply _).comp hu
    · simp only [List.getElem?_ofFn, hk, dite_false, Option.getD_none]
      exact continuous_const
  simp only [List.getElem?_append, List.length_append, List.length_ofFn]
  split_ifs
  · exact hone f hf _
  · exact hone g hg _
  · exact hone h hh _

variable (c : FiniteChartCode) (b : Fin c.blocks)

/-- The block parameter as a function of the first stage and the scaled integers. -/
def paramOf (z : FirstRead (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length ×
    (Fin (c.dim b) → ℝ)) : BlockParameter :=
  (fun i => ((List.ofFn z.2 ++ List.ofFn (fun i => (z.1.1 i).1) ++ List.ofFn z.1.2)[i]?).getD 0,
    fun s => if h : s < (compiledLayout c b).sweeps.length then (z.1.1 ⟨s,h⟩).2.2
      else stepWordPath 1 [])

theorem paramOf_continuous : Continuous (paramOf c b) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun s => ?_)
  · exact entry_continuous (fun z : FirstRead (compiledLayout c b).sweeps.length
        (compiledLayout c b).chunks.length × (Fin (c.dim b) → ℝ) => z.2)
      (fun z i => (z.1.1 i).1) (fun z => z.1.2) continuous_snd (by fun_prop) (by fun_prop) i
  · by_cases h : s < (compiledLayout c b).sweeps.length
    · simp only [h, dite_true]
      exact ((continuous_apply _).comp continuous_fst.fst).snd.snd
    · simp only [h, dite_false]; exact continuous_const

theorem paramOf_exact (P : ℝ) (a : BlockAtom c b) :
    blockParameter a P = paramOf c b (firstRead c b P a.1.1, fun i => (a.1.2 i : ℝ) / P) := by
  have hlen : ∀ i, ((P1405.rawWord a.1.1 i).length : ℝ) = (a.1.1.1.1 i : ℝ) := fun i => by
    simp [P1405.rawWord]
  refine Prod.ext ?_ ?_
  · simp only [blockParameter, paramOf, firstRead, readW, hlen]
  · funext s
    by_cases h : s < (compiledLayout c b).sweeps.length
    · simp only [blockParameter, paramOf, firstRead, readW, blockSweepPath, h, dite_true]; rfl
    · simp only [blockParameter, paramOf, blockSweepPath, h, dite_false]
      exact stepWordPath_nil P 1

theorem disc_vanishes (δ : ℝ) (hδ : 0 < δ) (P : ℕ → ℝ) (hP1 : ∀ j, 1 < P j)
    (hP : Tendsto P atTop atTop) :
    Tendsto (fun j => S13.firstLaw (chartReferenceRecipe c b) (P j) {a | δ ≤ discOf c b (P j) a})
      atTop (𝓝 0) := by
  let N : ℝ := ((compiledLayout c b).chunks.length : ℝ)
  have hN : 0 ≤ N := by positivity
  set η : ℝ := δ / (N + 1)
  have hη : 0 < η := by positivity
  have hlim : Tendsto (fun j => ∑ _i : Fin (compiledLayout c b).chunks.length,
      ENNReal.ofReal (192 * Real.exp 5 / (η ^ 2 * P j))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => ENNReal.ofReal (192 * Real.exp 5 / (η ^ 2 * P j))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
        (hP.const_mul_atTop (by positivity)))
    simpa using tendsto_finsetSum
      (Finset.univ : Finset (Fin (compiledLayout c b).chunks.length)) fun _ _ => h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun j => ?_
  have hsub : {a | δ ≤ discOf c b (P j) a} ⊆ ⋃ i, {a | η ≤ |(rawDiscrepancy a i : ℝ)| / |P j|} := by
    intro a ha
    by_contra hn
    simp only [mem_iUnion, not_exists] at hn
    have h1 : discOf c b (P j) a ≤ N * η := by
      unfold discOf
      refine (Finset.sum_le_card_nsmul _ _ η fun i _ => (not_le.1 (hn i)).le).trans ?_
      simp [N]
    have h2 : N * η < δ := by
      simp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    exact absurd (le_trans (show δ ≤ _ from ha) h1) (not_le.2 h2)
  exact (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    (Finset.sum_le_sum fun i _ => first_chebyshev c b (P j) (hP1 j) i η hη))

/-- **Limit law of the parameters of one block.** -/
theorem block_limit (hc : c.Separable) (P : ℕ → ℝ) (hP1 : ∀ j, 1 < P j)
    (hP : Tendsto P atTop atTop) :
    ∃ R : Measure BlockParameter, IsProbabilityMeasure R ∧ S03.WeakLimit
      (fun j => (referenceBlockLaw c b (P j)).map fun a => blockParameter a (P j)) R := by
  obtain ⟨ν, hν, hνl⟩ := first_limit c b P hP1 hP
  obtain ⟨κ, hκ, hκc, hκl⟩ := fibre_limit c b hc
  obtain ⟨R, hR, hRl⟩ := stage_weak
    (fun j => S13.firstLaw (chartReferenceRecipe c b) (P j))
    (fun j => S13.normalizeOr_probability _ _) ν hν (fun _ => univ) (fun j => discOf c b (P j))
    (fun j => firstRead c b (P j)) (fun j => S13.completionLaw (chartReferenceRecipe c b) (P j))
    (fun j t => S13.normalizeOr_probability _ _) (fun j o i => (o i : ℝ) / P j)
    (fun j => measurable_of_countable _) κ hκ hκc
    (fun φ t x hφ _ hd hx => hκl (P ∘ φ) t x (fun k => zero_lt_one.trans (hP1 _)) (hP.comp hφ) hd hx)
    (fun j t => Finset.sum_nonneg fun _ _ => by positivity)
    (.of_forall fun j => by simp) (fun δ hδ => disc_vanishes c b δ hδ P hP1 hP) hνl
    (paramOf c b) (paramOf_continuous c b) (paramOf_continuous c b).measurable
  refine ⟨R, hR, ?_⟩
  convert hRl using 2 with j
  have hk := S13.kernelOrZero_markov
    (fun z : RawOf c b × (Fin (c.dim b) → ℤ) => S13.terminalLaw (chartReferenceRecipe c b) z.2)
    (measurable_of_countable _) (fun _ => S13.normalizeOr_probability _ _)
  have hk2 := S13.kernelOrZero_markov (S13.completionLaw (chartReferenceRecipe c b) (P j))
    (measurable_of_countable _) (fun _ => S13.normalizeOr_probability _ _)
  have hp : IsProbabilityMeasure (S13.firstLaw (chartReferenceRecipe c b) (P j)) :=
    S13.normalizeOr_probability _ _
  have e : (referenceBlockLaw c b (P j)).fst =
      S13.firstLaw (chartReferenceRecipe c b) (P j) ⊗ₘ
        S13.kernelOrZero (S13.completionLaw (chartReferenceRecipe c b) (P j)) := by
    change (S13.referenceExperiment (chartReferenceRecipe c b) (P j)).fst = _
    rw [S13.referenceExperiment, Measure.fst_compProd]
  rw [← e, Measure.fst, Measure.map_map (measurable_of_countable _) measurable_fst]
  congr 1
  funext a
  exact paramOf_exact c b (P j) a

/-- **Limit law of the parameters of all blocks.** -/
theorem blocks_limit (hc : c.Separable) (P : ℕ → ℝ) (hP1 : ∀ j, 1 < P j)
    (hP : Tendsto P atTop atTop) :
    ∃ R : Measure (Fin c.blocks → BlockParameter), IsProbabilityMeasure R ∧ S03.WeakLimit
      (fun j => (Measure.pi fun b => referenceBlockLaw c b (P j)).map (paramsOf c (P j))) R := by
  choose R hR hRl using fun b => block_limit c b hc P hP1 hP
  refine ⟨Measure.pi R, inferInstance, ?_⟩
  have h := P1429.weak_pi _ R hRl fun b => by rw [measure_univ]; exact one_ne_zero
  convert h using 2 with j
  have := fun b => blockLaw_probability c b (P j)
  have hm : ∀ b, Measurable fun a : BlockAtom c b => blockParameter a (P j) :=
    fun b => measurable_of_countable _
  have := fun b => map_prob (referenceBlockLaw c b (P j)) (hm b)
  exact Measure.pi_map_pi fun b => (hm b).aemeasurable

end CriticalFK.P1757
