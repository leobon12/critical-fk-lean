import CriticalFK.P1330Blocks
import CriticalFK.P1429Product
import CriticalFK.P1298Moving
import CriticalFK.P1298Weak
import CriticalFK.P1332Outline
import Mathlib.MeasureTheory.Integral.Layercake

/-! P1757, soft part: laws which are close in total variation to weakly convergent laws converge;
weak limits of a two-stage experiment whose second stage is asymptotically continuous. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P1757

/-- One-sided closeness of two probability laws on all events, seen by a bounded test. -/
theorem test_le {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ S, MeasurableSet S → μ S ≤ ν S + ENNReal.ofReal ε) (f : E →ᵇ ℝ) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν + 2 * ‖f‖ * ε := by
  set M := 2 * ‖f‖
  have hM : 0 ≤ M := by positivity
  let g : E → ℝ := fun x => f x + ‖f‖
  have hgm : Measurable g := f.continuous.measurable.add_const _
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    have := (abs_le.1 (f.norm_coe_le_norm x)).1; simp only [g]; linarith
  have hgM : ∀ x, g x ≤ M := fun x => by
    have := (abs_le.1 (f.norm_coe_le_norm x)).2; simp only [g, M]; linarith
  have key : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (g x) ∂ν + ENNReal.ofReal (M * ε) := by
    rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hg0) hgm.aemeasurable,
      lintegral_eq_lintegral_meas_lt ν (ae_of_all _ hg0) hgm.aemeasurable]
    calc _ ≤ ∫⁻ t in Ioi (0:ℝ), (ν {a | t < g a} +
          (Iio M).indicator (fun _ => ENNReal.ofReal ε) t) := by
          refine lintegral_mono fun t => ?_
          by_cases ht : t < M
          · rw [indicator_of_mem (mem_Iio.2 ht)]
            exact h _ (measurableSet_lt measurable_const hgm)
          · have : {a | t < g a} = ∅ := by
              ext a; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
              exact (hgM a).trans (not_lt.1 ht)
            rw [this, measure_empty]; exact zero_le
      _ = _ := by
          rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Iio),
            lintegral_indicator measurableSet_Iio, setLIntegral_const, Measure.restrict_apply
              measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo, sub_zero,
            ← ENNReal.ofReal_mul hε, mul_comm ε]
  have hi : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ],
      ∫⁻ x, ENNReal.ofReal (g x) ∂ρ = ENNReal.ofReal (∫ x, f x ∂ρ + ‖f‖) := by
    intro ρ _
    have hf : Integrable (fun x => f x) ρ := f.integrable _
    have hg : Integrable g ρ := hf.add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0)]
    congr 1
    simp only [g]
    rw [integral_add hf (integrable_const _)]; simp
  rw [hi μ, hi ν] at key
  have h0 : 0 ≤ ∫ x, f x ∂ν + ‖f‖ := by
    have : ∫ x, g x ∂ν = ∫ x, f x ∂ν + ‖f‖ := by
      simp only [g]; rw [integral_add (f.integrable _) (integrable_const _)]; simp
    rw [← this]; exact integral_nonneg hg0
  rw [← ENNReal.ofReal_add h0 (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  linarith

theorem test_close {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ S, MeasurableSet S → μ S ≤ ν S + ENNReal.ofReal ε) (f : E →ᵇ ℝ) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ 2 * ‖f‖ * ε := by
  have h1 := test_le μ ν ε hε h f
  have h2 := test_le μ ν ε hε h (-f)
  simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg, norm_neg] at h2
  rw [abs_le]; constructor <;> linarith

/-- **Soft lemma.** Laws which are, for every ε, eventually ε-close on all events to a weakly
convergent sequence of laws, converge themselves. -/
theorem soft_limit {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetrizableSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    (μ : ℕ → Measure E) (hμ : ∀ j, IsProbabilityMeasure (μ j))
    (h : ∀ ε : ℝ, 0 < ε → ∃ (σ : ℕ → Measure E) (σ₀ : Measure E),
      (∀ j, IsProbabilityMeasure (σ j)) ∧ IsProbabilityMeasure σ₀ ∧ S03.WeakLimit σ σ₀ ∧
        ∀ᶠ j in atTop, ∀ S, MeasurableSet S → μ j S ≤ σ j S + ENNReal.ofReal ε) :
    ∃ R : Measure E, IsProbabilityMeasure R ∧ S03.WeakLimit μ R := by
  have hc : ∀ f : E →ᵇ ℝ, CauchySeq fun j => ∫ x, f x ∂μ j := by
    intro f
    have hx : ∀ m : ℕ, ∃ v : ℕ → ℝ, CauchySeq v ∧ ∀ᶠ j in atTop,
        |∫ x, f x ∂μ j - v j| ≤ 2 * ‖f‖ * (1 / ((m:ℝ) + 1)) := by
      intro m
      obtain ⟨σ, σ₀, h1, h2, h3, h4⟩ := h (1 / ((m:ℝ) + 1)) (by positivity)
      exact ⟨fun j => ∫ x, f x ∂σ j, (h3.2.2 f).cauchySeq, h4.mono fun j hj =>
        test_close _ _ _ (by positivity) hj f⟩
    choose v hv1 hv2 using hx
    refine P1332.cauchy_of_approximations _ v hv1 fun ε hε => ?_
    have ht : Tendsto (fun m : ℕ => 2 * ‖f‖ * (1 / ((m:ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * ‖f‖)
    obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    exact ⟨m, (hv2 m).mono fun j hj => hj.trans_lt hm⟩
  refine P1297.weakLimit_of_tight_cauchy μ hμ ?_ hc
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε / 2 := by
    obtain ⟨q, hq0, hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
    exact ⟨q, by exact_mod_cast hq0, by simpa using hq.le⟩
  obtain ⟨σ, σ₀, h1, h2, h3, h4⟩ := h δ hδ0
  obtain ⟨K, hK, hKs⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (P1330.tight_of_weak σ σ₀ h1 h2 h3) (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨N, hN⟩ := eventually_atTop.1 h4
  have hs : ∀ j, ∃ C, IsCompact C ∧ μ j Cᶜ ≤ ε := fun j => by
    have := hμ j
    have ht : S03.WeakLimit (fun _ : ℕ => μ j) (μ j) :=
      ⟨fun _ => inferInstance, inferInstance, fun _ => tendsto_const_nhds⟩
    obtain ⟨C, hC, hCs⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (P1330.tight_of_weak (fun _ => μ j) (μ j) (fun _ => hμ j) (hμ j) ht) ε hε
    exact ⟨C, hC, hCs _ ⟨0, rfl⟩⟩
  choose C hC hCs using hs
  refine ⟨K ∪ ⋃ j ∈ Finset.range N, C j, hK.union
    ((Finset.range N).isCompact_biUnion fun j _ => hC j), ?_⟩
  rintro _ ⟨j, rfl⟩
  by_cases hj : j < N
  · refine (measure_mono (compl_subset_compl.2 fun x hx => ?_)).trans (hCs j)
    exact Or.inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hj)) hx)
  · refine (measure_mono (compl_subset_compl.2 subset_union_left)).trans ?_
    refine (hN j (not_lt.1 hj) _ hK.isClosed.measurableSet.compl).trans ?_
    exact (add_le_add (hKs _ ⟨j, rfl⟩) hδ).trans (ENNReal.add_halves ε).le

/-- A weakly continuous family of probability laws as a kernel. -/
def famKernel {X N : Type} [TopologicalSpace X] [SequentialSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace N] [PseudoMetrizableSpace N] [MeasurableSpace N] [BorelSpace N]
    (κ : X → Measure N) (h : ∀ (u : ℕ → X) (u₀ : X), Tendsto u atTop (𝓝 u₀) →
      S03.WeakLimit (fun j => κ (u j)) (κ u₀)) : Kernel X N := ⟨κ, P1429.weak_measurable κ h⟩

/-- **Two-stage experiments.** -/
theorem stage_limit {T X N : Type} [MeasurableSpace T] [Countable T] [MeasurableSingletonClass T]
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace N] [PseudoMetrizableSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N]
    (μ : ℕ → Measure T) (hμ : ∀ j, IsProbabilityMeasure (μ j)) (ν : Measure X)
    (hν : IsProbabilityMeasure ν) (A : ℕ → Set T) (D : ℕ → T → ℝ) (Y : ℕ → T → X)
    (L : ℕ → T → Measure N) (hL : ∀ j t, IsProbabilityMeasure (L j t)) (κ : X → Measure N)
    (hκ : ∀ x, IsProbabilityMeasure (κ x))
    (hκc : ∀ (u : ℕ → X) (u₀ : X), Tendsto u atTop (𝓝 u₀) →
      S03.WeakLimit (fun j => κ (u j)) (κ u₀))
    (h : ∀ (φ : ℕ → ℕ) (t : ℕ → T) (x : X), Tendsto φ atTop atTop →
      (∀ k, t k ∈ A (φ k)) → Tendsto (fun k => D (φ k) (t k)) atTop (𝓝 0) →
      Tendsto (fun k => Y (φ k) (t k)) atTop (𝓝 x) →
      S03.WeakLimit (fun k => L (φ k) (t k)) (κ x))
    (hD : ∀ j t, 0 ≤ D j t) (hA : ∀ᶠ j in atTop, μ j (A j)ᶜ = 0)
    (hD0 : ∀ δ : ℝ, 0 < δ → Tendsto (fun j => μ j {t | δ ≤ D j t}) atTop (𝓝 0))
    (hw : S03.WeakLimit (fun j => (μ j).map (Y j)) ν) (F : X × N →ᵇ ℝ) :
    Tendsto (fun j => ∫ t, ∫ n, F (Y j t, n) ∂L j t ∂μ j) atTop
      (𝓝 (∫ z, F z ∂(ν ⊗ₘ famKernel κ hκc))) := by
  have : IsMarkovKernel (famKernel κ hκc) := ⟨hκ⟩
  have hYm : ∀ j, Measurable (Y j) := fun j => measurable_of_countable _
  let r : X → ℝ := fun x => ∫ n, F (x, n) ∂κ x
  have hne : ∀ x, κ x univ ≠ 0 := fun x => by rw [(hκ x).measure_univ]; exact one_ne_zero
  have hrc : Continuous r := continuous_iff_seqContinuous.2 fun u u₀ hu =>
    P1298.moving_limit _ _ (hκc u u₀ hu) (hne _) u u₀ hu F
  have hb : ∀ (ρ : Measure N) [IsProbabilityMeasure ρ] (x : X), |∫ n, F (x, n) ∂ρ| ≤ ‖F‖ := by
    intro ρ _ x
    have := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun n => F (x, n))
      (ae_of_all _ fun n => F.norm_coe_le_norm (x, n))
    simpa using this
  have hrb : ∀ x, |r x| ≤ ‖F‖ := fun x => hb _ x
  let q : ℕ → T → ℝ := fun j t => ∫ n, F (Y j t, n) ∂L j t
  have hqb : ∀ j t, |q j t| ≤ ‖F‖ := fun j t => hb _ _
  have hprob := fun ε hε => P1298.mapping_in_probability μ ν A D Y hYm q r hrc
    (fun φ t x h1 h2 h3 h4 => P1298.moving_limit _ _ (h φ t x h1 h2 h3 h4) (hne x) _ x h4 F)
    hD hA hD0 hw ε hε
  have hsmall := P1298.integral_small μ (fun j t => q j t - r (Y j t))
    (fun j => measurable_of_countable _) (‖F‖ + ‖F‖)
    (fun j t => (abs_sub _ _).trans (add_le_add (hqb j t) (hrb _))) hprob
  let R : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup r hrc ‖F‖ hrb
  have h1 := hw.2.2 R
  have h2 : Tendsto (fun j => ∫ t, q j t ∂μ j - ∫ x, R x ∂(μ j).map (Y j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) hsmall
    rw [integral_map (hYm j).aemeasurable R.continuous.measurable.aestronglyMeasurable]
    have i1 := P1298.bdd_integrable (μ j) (measurable_of_countable (q j)) ‖F‖ (hqb j)
    have i2 := P1298.bdd_integrable (μ j) (measurable_of_countable fun t => R (Y j t)) ‖F‖
      (fun t => hrb _)
    rw [← integral_sub i1 i2]
    exact abs_integral_le_integral_abs
  have h3 := h2.add h1
  rw [zero_add] at h3
  have e : ∫ z, F z ∂(ν ⊗ₘ famKernel κ hκc) = ∫ x, R x ∂ν :=
    Measure.integral_compProd (F.integrable _)
  rw [e]
  exact h3.congr fun j => sub_add_cancel _ _

/-- Normalized finite measures. -/
def unit {N : Type} [MeasurableSpace N] (μ : Measure N) : Measure N := (μ univ)⁻¹ • μ

theorem unit_probability {N : Type} [MeasurableSpace N] (μ : Measure N) [IsFiniteMeasure μ]
    (h : μ univ ≠ 0) : IsProbabilityMeasure (unit μ) :=
  ⟨by rw [unit, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩

theorem unit_integral {N : Type} [MeasurableSpace N] (μ : Measure N) [IsFiniteMeasure μ]
    (f : N → ℝ) : ∫ x, f x ∂unit μ = (∫ x, f x ∂μ) / ∫ _x, (1:ℝ) ∂μ := by
  rw [unit, integral_smul_measure, integral_const, smul_eq_mul, smul_eq_mul, mul_one,
    ENNReal.toReal_inv, div_eq_inv_mul]; rfl

theorem unit_limit {N : Type} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
    {μ : ℕ → Measure N} {ν : Measure N} (h : S03.WeakLimit μ ν) (h0 : ν univ ≠ 0)
    (hμ : ∀ j, μ j univ ≠ 0) : S03.WeakLimit (fun j => unit (μ j)) (unit ν) := by
  have := h.1
  have := h.2.1
  refine ⟨fun j => (have := unit_probability (μ j) (hμ j); inferInstance),
    (have := unit_probability ν h0; inferInstance), fun f => ?_⟩
  simp only [unit_integral]
  refine (h.2.2 f).div (h.2.2 (BoundedContinuousFunction.const _ 1)) ?_
  change ∫ _x, (1:ℝ) ∂ν ≠ 0
  rw [integral_const, smul_eq_mul, mul_one]
  exact ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩

end CriticalFK.P1757
