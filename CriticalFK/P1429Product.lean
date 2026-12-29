import CriticalFK.P1298Moving
import CriticalFK.P562RawMass
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-! Products of finite measures: weak limits, products of countable sums of point masses, and
measurability of weakly continuous families. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1429

theorem bdd_int {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X →ᵇ ℝ) : Integrable f μ :=
  Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
    (ae_of_all _ fun x => f.norm_coe_le_norm x)

/-- A product of finite measures, with its total mass split off. -/
theorem pi_normalize {n : ℕ} {X : Type} [Nonempty X] [MeasurableSpace X]
    (F : Fin n → FiniteMeasure X) :
    Measure.pi (fun i => (F i : Measure X)) =
      (∏ i, (F i).mass) • (ProbabilityMeasure.pi fun i => (F i).normalize : Measure (Fin n → X)) := by
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, ProbabilityMeasure.toMeasure_pi, Measure.pi_pi, ENNReal.smul_def,
    smul_eq_mul, ENNReal.ofNNReal_finsetProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congrArg (fun G : FiniteMeasure X => (G : Measure X) (s i))
    (F i).self_eq_mass_smul_normalize
  simp only [FiniteMeasure.toMeasure_smul, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul] at h
  exact h.symm

theorem weak_pi {n : ℕ} {X : Type} [TopologicalSpace X] [PseudoMetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Fin n → Measure X) (ν : Fin n → Measure X)
    (h : ∀ i, S03.WeakLimit (fun j => μ j i) (ν i)) (h0 : ∀ i, ν i univ ≠ 0) :
    S03.WeakLimit (fun j => Measure.pi (μ j)) (Measure.pi ν) := by
  have hμ : ∀ j i, IsFiniteMeasure (μ j i) := fun j i => (h i).1 j
  have hν : ∀ i, IsFiniteMeasure (ν i) := fun i => (h i).2.1
  refine ⟨fun j => inferInstance, inferInstance, fun f => ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : ∀ j, μ j = ν := fun j => Subsingleton.elim _ _
      simp only [this]; exact tendsto_const_nhds
    · exact (h0 ⟨0,hn⟩ (by rw [univ_eq_empty_iff.2 hX, measure_empty])).elim
  let F : ℕ → Fin n → FiniteMeasure X := fun j i => ⟨μ j i, hμ j i⟩
  let G : Fin n → FiniteMeasure X := fun i => ⟨ν i, hν i⟩
  have hF : ∀ i, Tendsto (fun j => F j i) atTop (𝓝 (G i)) := fun i =>
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 (h i).2.2
  have hG : ∀ i, G i ≠ 0 := by
    intro i hz
    have : (G i : Measure X) = 0 := by rw [hz]; rfl
    exact h0 i (by change (G i : Measure X) univ = 0; rw [this]; rfl)
  have hn := fun i => (FiniteMeasure.tendsto_normalize_iff_tendsto (hG i)).2 (hF i)
  have hp : Tendsto (fun j => ProbabilityMeasure.pi fun i => (F j i).normalize) atTop
      (𝓝 (ProbabilityMeasure.pi fun i => (G i).normalize)) :=
    (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 fun i => (hn i).1)
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hp f
  have hm : Tendsto (fun j => ((∏ i, (F j i).mass : ℝ≥0) : ℝ)) atTop
      (𝓝 ((∏ i, (G i).mass : ℝ≥0) : ℝ)) :=
    NNReal.tendsto_coe.2 (tendsto_finsetProd _ fun i _ => (hn i).2)
  have e : ∀ H : Fin n → FiniteMeasure X, ∫ x, f x ∂Measure.pi (fun i => (H i : Measure X)) =
      ((∏ i, (H i).mass : ℝ≥0) : ℝ) *
        ∫ x, f x ∂(ProbabilityMeasure.pi fun i => (H i).normalize : Measure (Fin n → X)) := by
    intro H
    rw [pi_normalize H, integral_smul_nnreal_measure]
    rfl
  exact ((hm.mul hi).congr fun j => (e (F j)).symm).trans_eq (congrArg 𝓝 (e G).symm)

/-- A product of countable sums of point masses. -/
theorem pi_sum_dirac {n : ℕ} {X W : Type} [Countable W] [MeasurableSpace X]
    (a : Fin n → W → ℝ≥0∞) (p : Fin n → W → X)
    [∀ i, IsFiniteMeasure (Measure.sum fun w => a i w • Measure.dirac (p i w))] :
    Measure.pi (fun i => Measure.sum fun w => a i w • Measure.dirac (p i w)) =
      Measure.sum fun w : Fin n → W => (∏ i, a i (w i)) • Measure.dirac fun i => p i (w i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs)]
  have e : ∀ i, (Measure.sum fun w => a i w • Measure.dirac (p i w)) (s i) =
      ∑' w, a i w * (s i).indicator 1 (p i w) := fun i => by
    rw [Measure.sum_apply _ (hs i)]
    exact tsum_congr fun w => by rw [Measure.smul_apply, Measure.dirac_apply' _ (hs i), smul_eq_mul]
  simp only [e]
  rw [← P562.tsum_fin_dependent_prod fun i w => a i w * (s i).indicator 1 (p i w)]
  refine tsum_congr fun w => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), smul_eq_mul,
    Finset.prod_mul_distrib]
  congr 1
  by_cases h : ∀ i, p i (w i) ∈ s i
  · rw [indicator_of_mem (by simpa [mem_univ_pi] using h)]
    exact (Finset.prod_eq_one fun i _ => by rw [indicator_of_mem (h i)]; rfl).symm
  · rw [indicator_of_notMem (by simpa [mem_univ_pi] using h)]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

/-- A weakly continuous family of finite measures is a measurable family. -/
theorem weak_measurable {U X : Type} [TopologicalSpace U] [SequentialSpace U]
    [MeasurableSpace U] [BorelSpace U] [TopologicalSpace X]
    [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X] (κ : U → Measure X)
    (h : ∀ (u : ℕ → U) (u₀ : U), Tendsto u atTop (𝓝 u₀) →
      S03.WeakLimit (fun j => κ (u j)) (κ u₀)) : Measurable κ := by
  have hfin : ∀ u, IsFiniteMeasure (κ u) := fun u => (h (fun _ => u) u tendsto_const_nhds).2.1
  have hc : ∀ f : X →ᵇ ℝ, Measurable fun u => ∫ x, f x ∂κ u := fun f =>
    (continuous_iff_seqContinuous.2 fun u u₀ hu => (h u u₀ hu).2.2 f).measurable
  have hclosed : ∀ F : Set X, IsClosed F → Measurable fun u => κ u F := by
    intro F hF
    have hm : ∀ n : ℕ, Measurable fun u => ∫⁻ p, (hF.apprSeq n p : ℝ≥0∞) ∂κ u := by
      intro n
      let g : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun p => (hF.apprSeq n p : ℝ)) (by fun_prop) 1 fun p => by
          rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n p
      have e : ∀ u, ∫⁻ p, (hF.apprSeq n p : ℝ≥0∞) ∂κ u = ENNReal.ofReal (∫ p, g p ∂κ u) :=
        fun u => by
        rw [ofReal_integral_eq_lintegral_ofReal (bdd_int _ g)
          (ae_of_all _ fun p => NNReal.coe_nonneg _)]
        exact lintegral_congr fun p => (ENNReal.ofReal_coe_nnreal).symm
      simp only [e]
      exact ENNReal.measurable_ofReal.comp (hc g)
    refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun t => ?_)
    exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hF _
  refine Measurable.measure_of_isPiSystem (S := {F : Set X | IsClosed F}) ?_ isPiSystem_isClosed
    (fun F hF => hclosed F hF) (hclosed univ isClosed_univ)
  rw [← borel_eq_generateFrom_isClosed]; exact BorelSpace.measurable_eq

end CriticalFK.P1429
