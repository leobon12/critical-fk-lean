import CriticalFK.S15StatementsTrials

/-! P348: first clause of U8.2-trials. The exponential moment of the number of selected failures under a product of kernels. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348

theorem one_moment {V : Type} [MeasurableSpace V] (μ : Measure V) [IsProbabilityMeasure μ] {A : Set V} (hA : MeasurableSet A)
    {q R : ℝ≥0∞} (hq : μ A ≤ q) (hR : 1 ≤ R) : ∫⁻ v, (if v ∈ A then R else 1) ∂μ ≤ 1 + (R - 1) * q := by
  have e : ∀ v, (if v ∈ A then R else 1) = 1 + A.indicator (fun _ => R - 1) v := by
    intro v
    by_cases h : v ∈ A
    · simp [h, add_tsub_cancel_of_le hR]
    · simp [h]
  simp only [e]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul, lintegral_indicator_const hA]
  gcongr

theorem kernel_clause (E V : Type) [MeasurableSpace E] [MeasurableSpace V] [StandardBorelSpace V]
    (P : Measure E) [IsProbabilityMeasure P] (n : ℕ)
    (κ : Fin n → Kernel E V) [∀ i, IsMarkovKernel (κ i)]
    (selected : E → Finset (Fin n)) (bad : Fin n → E → Set V) (q : ℝ≥0∞)
    (_ : Measurable selected) (hb : ∀ i, MeasurableSet {p : E × V | p.2 ∈ bad i p.1})
    (hq : ∀ e i, i ∈ selected e → κ i e (bad i e) ≤ q) (r : ℝ) (hr : 1 ≤ r) (e : E) :
    (∫⁻ v, ENNReal.ofReal r ^ ((selected e).filter (fun i => v i ∈ bad i e)).card
        ∂Measure.pi (fun i => κ i e)) ≤ (1 + (ENNReal.ofReal r - 1) * q) ^ (selected e).card := by
  have hR : 1 ≤ ENNReal.ofReal r := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hm : ∀ i, MeasurableSet (bad i e) := fun i => hb i |>.preimage measurable_prodMk_left
  let f : Fin n → V → ℝ≥0∞ := fun i v => if i ∈ selected e then (if v ∈ bad i e then ENNReal.ofReal r else 1) else 1
  have hf : ∀ i, Measurable (f i) := by
    intro i
    by_cases h : i ∈ selected e
    · simp only [f, h, if_true]; exact Measurable.ite (hm i) measurable_const measurable_const
    · simp only [f, h, if_false]; exact measurable_const
  have e1 : ∀ v : Fin n → V, ENNReal.ofReal r ^ ((selected e).filter (fun i => v i ∈ bad i e)).card = ∏ i, f i (v i) := by
    intro v
    rw [Finset.card_filter, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_subset (Finset.subset_univ (selected e))]
    · refine Finset.prod_congr rfl fun i hi => ?_
      by_cases h : v i ∈ bad i e <;> simp [f, hi, h]
    · intro i _ hi; simp [f, hi]
  simp only [e1]
  have e2 := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi fun i => κ i e) Finset.univ (fun i v => f i (v i))
    (iIndepFun_pi fun i => (hf i).aemeasurable) fun i => (hf i).comp (measurable_pi_apply i)
  have e3 : ∀ i, ∫⁻ v, f i (v i) ∂Measure.pi (fun i => κ i e) = ∫⁻ v, f i v ∂κ i e := fun i =>
    (measurePreserving_eval (fun i => κ i e) i).lintegral_comp (hf i)
  rw [e2]
  simp only [e3]
  rw [← Finset.prod_subset (Finset.subset_univ (selected e)), ← Finset.prod_const]
  · refine Finset.prod_le_prod' fun i hi => ?_
    simp only [f, hi, if_true]
    exact one_moment (κ i e) (hm i) (hq e i hi) hR
  · intro i _ hi; simp [f, hi]

end CriticalFK.P348
