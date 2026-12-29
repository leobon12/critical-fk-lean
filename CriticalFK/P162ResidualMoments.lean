import CriticalFK.P162Coupling

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162

lemma integral_coupling_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {γ : Measure (X × Y)} (h : γ.map Prod.fst = μ)
    {f : X → ℝ} (hf : Measurable f) :
    (∫ p, f p.1 ∂γ) = ∫ x, f x ∂μ := by
  rw [← h, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

lemma integral_coupling_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Y} {γ : Measure (X × Y)} (h : γ.map Prod.snd = ν)
    {f : Y → ℝ} (hf : Measurable f) :
    (∫ p, f p.2 ∂γ) = ∫ x, f x ∂ν := by
  rw [← h, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]

lemma coupled_residual_mean {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {γ : Measure (X × Y)} [IsProbabilityMeasure γ]
    (h1 : γ.map Prod.fst = μ) (h2 : γ.map Prod.snd = ν)
    {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C : ℝ} (hb1 : ∀ x, |f x| ≤ C) (hb2 : ∀ y, |g y| ≤ C) :
    (∫ p, (f p.1 - g p.2) ∂γ) = (∫ x, f x ∂μ) - ∫ y, g y ∂ν := by
  rw [integral_sub (f := fun p : X × Y => f p.1) (g := fun p => g p.2)
    (Integrable.of_bound (hf.comp measurable_fst).aestronglyMeasurable C (.of_forall fun p => hb1 p.1))
    (Integrable.of_bound (hg.comp measurable_snd).aestronglyMeasurable C (.of_forall fun p => hb2 p.2)),
    integral_coupling_fst h1 hf, integral_coupling_snd h2 hg]

lemma coupled_residual_second {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {γ : Measure (X × Y)} [IsProbabilityMeasure γ]
    (h1 : γ.map Prod.fst = μ) (h2 : γ.map Prod.snd = ν)
    {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hb1 : ∀ x, |f x| ≤ C) (hb2 : ∀ y, |g y| ≤ C) :
    (∫ p, (f p.1 - g p.2) ^ 2 ∂γ) ≤
      2 * ((∫ x, f x ^ 2 ∂μ) + ∫ y, g y ^ 2 ∂ν) := by
  have hi (k : X × Y → ℝ) (hk : Measurable k) (hb : ∀ p, |k p| ≤ 2 * C) :
      Integrable (fun p => k p ^ 2) γ := by
    apply Integrable.of_bound (hk.pow_const 2).aestronglyMeasurable ((2 * C) ^ 2)
    exact .of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hb p)
  have hi1 : Integrable (fun p : X × Y => f p.1 ^ 2) γ :=
    hi _ (hf.comp measurable_fst) (fun p => (hb1 _).trans (by linarith))
  have hi2 : Integrable (fun p : X × Y => g p.2 ^ 2) γ :=
    hi _ (hg.comp measurable_snd) (fun p => (hb2 _).trans (by linarith))
  have hi3 := hi (fun p => f p.1 - g p.2)
    ((hf.comp measurable_fst).sub (hg.comp measurable_snd))
    (fun p => (abs_sub _ _).trans (by linarith [hb1 p.1, hb2 p.2]))
  calc
    _ ≤ ∫ p, 2 * (f p.1 ^ 2 + g p.2 ^ 2) ∂γ :=
      integral_mono hi3 ((hi1.add hi2).const_mul _) fun p => by nlinarith [sq_nonneg (f p.1 + g p.2)]
    _ = _ := by
      rw [integral_const_mul, integral_add hi1 hi2,
        integral_coupling_fst h1 (hf.pow_const 2), integral_coupling_snd h2 (hg.pow_const 2)]

lemma label_integral_sub_le {G : Type} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (μ ν : Measure G) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (r : G → ℝ) {C : ℝ} (hb : ∀ a, |r a| ≤ C) :
    |(∫ a, r a ∂μ) - ∫ a, r a ∂ν| ≤ C * labelError μ ν := by
  have hi (ρ : Measure G) [IsProbabilityMeasure ρ] : Integrable r ρ :=
    Integrable.of_bound (measurable_of_countable r).aestronglyMeasurable C (.of_forall hb)
  rw [integral_fintype (hi μ), integral_fintype (hi ν), ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a, |μ.real {a} • r a - ν.real {a} • r a| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ
        (fun a => μ.real {a} • r a - ν.real {a} • r a)
    _ ≤ ∑ a, C * |μ.real {a} - ν.real {a}| := by
      apply Finset.sum_le_sum
      intro a _
      rw [smul_eq_mul, smul_eq_mul, ← sub_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb a) (abs_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; rfl

lemma labelError_scaled_tendsto {G : Type} [Fintype G] [MeasurableSpace G]
    {μ ν : ℕ → Measure G} {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (h : ∀ a, Tendsto (fun n => c n * ((μ n).real {a} - (ν n).real {a})) atTop (𝓝 0)) :
    Tendsto (fun n => c n * labelError (μ n) (ν n)) atTop (𝓝 0) := by
  have H := tendsto_finset_sum Finset.univ (fun a _ => (h a).abs)
  simp only [abs_zero, Finset.sum_const_zero] at H
  convert H using 1
  ext n
  simp only [labelError, Finset.mul_sum, abs_mul, abs_of_nonneg (hc n)]

end CriticalFK.P162
