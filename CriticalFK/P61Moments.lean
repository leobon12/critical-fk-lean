import CriticalFK.P61Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P61

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {ν : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure ν]

lemma square_integral_kernel {N : Ω → X → ℝ} {f : X → ℝ} {B : ℝ}
    (hN : Measurable (Function.uncurry N)) (hf : Measurable f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hB : 0 ≤ B)
    (hNB : ∀ ω x, 0 ≤ N ω x ∧ N ω x ≤ B) :
    Integrable (fun ω => (∫ x, f x * N ω x ∂ν) ^ 2) P ∧
    (∫ ω, (∫ x, f x * N ω x ∂ν) ^ 2 ∂P) =
      ∫ q, f q.1 * f q.2 * (∫ ω, N ω q.1 * N ω q.2 ∂P) ∂ν.prod ν := by
  let F : Ω × (X × X) → ℝ := fun p =>
    (f p.2.1 * N p.1 p.2.1) * (f p.2.2 * N p.1 p.2.2)
  have hm : Measurable F :=
    ((hf.comp measurable_snd.fst).mul (hN.comp (measurable_fst.prodMk measurable_snd.fst))).mul
      ((hf.comp measurable_snd.snd).mul (hN.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hfb : ∀ ω x, 0 ≤ f x * N ω x ∧ f x * N ω x ≤ B := by
    intro ω x
    exact ⟨mul_nonneg (hf01 x).1 (hNB ω x).1,
      (mul_le_mul_of_nonneg_right (hf01 x).2 (hNB ω x).1).trans (by simpa using (hNB ω x).2)⟩
  have hi : Integrable F (P.prod (ν.prod ν)) :=
    Integrable.of_mem_Icc 0 (B ^ 2) hm.aemeasurable (ae_of_all _ fun p =>
      ⟨mul_nonneg (hfb p.1 p.2.1).1 (hfb p.1 p.2.2).1,
        by
          simpa only [F, pow_two] using mul_le_mul (hfb p.1 p.2.1).2
            (hfb p.1 p.2.2).2 (hfb p.1 p.2.2).1 hB⟩)
  have he : ∀ ω, (∫ q, F (ω, q) ∂ν.prod ν) = (∫ x, f x * N ω x ∂ν) ^ 2 := by
    intro ω
    simpa only [F, pow_two] using integral_prod_mul
      (fun x => f x * N ω x) (fun x => f x * N ω x) (μ := ν) (ν := ν)
  refine ⟨hi.integral_prod_left.congr (ae_of_all _ he), ?_⟩
  calc
    _ = ∫ ω, ∫ q, F (ω, q) ∂ν.prod ν ∂P := integral_congr_ae (ae_of_all _ fun ω => (he ω).symm)
    _ = ∫ q, ∫ ω, F (ω, q) ∂P ∂ν.prod ν := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with q
      have heF : (fun ω => F (ω, q)) =
          (fun ω => (f q.1 * f q.2) * (N ω q.1 * N ω q.2)) := by
        funext ω
        dsimp [F]
        ring
      rw [heF, integral_const_mul]

lemma square_sum_kernel_bound {J : Type*} [Fintype J]
    {N : Ω → X → ℝ} {f : J → X → ℝ} {B : ℝ}
    (hN : Measurable (Function.uncurry N)) (hf : ∀ j, Measurable (f j))
    (hf0 : ∀ j x, 0 ≤ f j x) (hfs : ∀ x, ∑ j, f j x ≤ 1)
    (hB : 0 ≤ B) (hNB : ∀ ω x, 0 ≤ N ω x ∧ N ω x ≤ B)
    {H : X × X → ℝ} (hH : Integrable H (ν.prod ν)) (hH0 : ∀ q, 0 ≤ H q)
    (hpair : ∀ᵐ q ∂ν.prod ν, (∫ ω, N ω q.1 * N ω q.2 ∂P) ≤ H q)
    {D : Set (X × X)} (hD : MeasurableSet D)
    (hsupp : ∀ j q, q ∉ D → f j q.1 * f j q.2 = 0) :
    Integrable (fun ω => ∑ j, (∫ x, f j x * N ω x ∂ν) ^ 2) P ∧
    (∫ ω, ∑ j, (∫ x, f j x * N ω x ∂ν) ^ 2 ∂P) ≤ ∫ q in D, H q ∂ν.prod ν := by
  have hf1 : ∀ j x, f j x ≤ 1 := fun j x =>
    (Finset.single_le_sum (fun k _ => hf0 k x) (Finset.mem_univ j)).trans (hfs x)
  have hsq := fun j => square_integral_kernel hN (hf j)
    (fun x => ⟨hf0 j x, hf1 j x⟩) hB hNB (P := P) (ν := ν)
  have hWi : ∀ j, Integrable (fun q => f j q.1 * f j q.2 * H q) (ν.prod ν) := by
    intro j
    apply hH.mono' ((((hf j).comp measurable_fst).mul
      ((hf j).comp measurable_snd)).aestronglyMeasurable.mul hH.aestronglyMeasurable)
    filter_upwards with q
    change ‖f j q.1 * f j q.2 * H q‖ ≤ H q
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (hf0 j q.1) (hf0 j q.2)) (hH0 q))]
    exact mul_le_of_le_one_left (hH0 q)
      ((mul_le_mul (hf1 j q.1) (hf1 j q.2) (hf0 j q.2) zero_le_one).trans_eq (by ring))
  have hki : ∀ j, Integrable
      (fun q => f j q.1 * f j q.2 * (∫ ω, N ω q.1 * N ω q.2 ∂P)) (ν.prod ν) := by
    intro j
    have hm : Measurable (fun p : (X × X) × Ω => N p.2 p.1.1 * N p.2 p.1.2) :=
      (hN.comp (measurable_snd.prodMk measurable_fst.fst)).mul
        (hN.comp (measurable_snd.prodMk measurable_fst.snd))
    apply (hWi j).mono'
      ((((hf j).comp measurable_fst).mul ((hf j).comp measurable_snd)).stronglyMeasurable.mul
        hm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
    filter_upwards [hpair] with q hq
    change ‖f j q.1 * f j q.2 * (∫ ω, N ω q.1 * N ω q.2 ∂P)‖ ≤
      f j q.1 * f j q.2 * H q
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hf0 j q.1) (hf0 j q.2))
      (integral_nonneg fun ω => mul_nonneg (hNB ω q.1).1 (hNB ω q.2).1))]
    exact mul_le_mul_of_nonneg_left hq (mul_nonneg (hf0 j q.1) (hf0 j q.2))
  refine ⟨integrable_finset_sum _ fun j _ => (hsq j).1, ?_⟩
  calc
    _ = ∑ j, ∫ ω, (∫ x, f j x * N ω x ∂ν) ^ 2 ∂P :=
      integral_finset_sum _ fun j _ => (hsq j).1
    _ = ∑ j, ∫ q, f j q.1 * f j q.2 * (∫ ω, N ω q.1 * N ω q.2 ∂P) ∂ν.prod ν := by
      apply Finset.sum_congr rfl
      intro j _
      exact (hsq j).2
    _ ≤ ∑ j, ∫ q, f j q.1 * f j q.2 * H q ∂ν.prod ν := by
      apply Finset.sum_le_sum
      intro j _
      apply integral_mono_ae (hki j) (hWi j)
      exact hpair.mono fun q hq => mul_le_mul_of_nonneg_left hq (mul_nonneg (hf0 j q.1) (hf0 j q.2))
    _ = ∫ q, ∑ j, f j q.1 * f j q.2 * H q ∂ν.prod ν :=
      (integral_finset_sum _ fun j _ => hWi j).symm
    _ ≤ ∫ q, D.indicator H q ∂ν.prod ν := by
      apply integral_mono (integrable_finset_sum _ fun j _ => hWi j) (hH.indicator hD)
      intro q
      change (∑ j, f j q.1 * f j q.2 * H q) ≤ D.indicator H q
      by_cases hq : q ∈ D
      · rw [indicator_of_mem hq, ← Finset.sum_mul]
        apply mul_le_of_le_one_left (hH0 q)
        calc
          (∑ j, f j q.1 * f j q.2) ≤ ∑ j, f j q.1 :=
            Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hf0 j q.1) (hf1 j q.2)
          _ ≤ 1 := hfs q.1
      · simp only [indicator_of_notMem hq, hsupp _ _ hq, zero_mul, Finset.sum_const_zero, le_refl]
    _ = _ := integral_indicator hD

end CriticalFK.P61
