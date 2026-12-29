import CriticalFK.P162Coupling
import MoT.Pf.S27_F1b

/-! Maximal estimates for bounded residuals of iid increments. Only temporal
independence is used; coordinates of a single increment may be dependent. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162

lemma integral_iid_coordinate {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (i : ℕ)
    {f : X → ℝ} (hf : Measurable f) :
    (∫ w, f (w i) ∂Measure.infinitePi (fun _ : ℕ => μ)) = ∫ x, f x ∂μ := by
  conv_rhs => rw [← Measure.infinitePi_map_eval (fun _ : ℕ => μ) i]
  rw [integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]

/-- Centering can only decrease the second moment. -/
lemma centered_second_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : MemLp f 2 μ) :
    (∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) ≤ ∫ x, f x ^ 2 ∂μ := by
  rw [← variance_eq_integral hf.aestronglyMeasurable.aemeasurable]
  exact variance_le_expectation_sq hf.aestronglyMeasurable

/-- Kolmogorov's inequality with the bounded deterministic drift exposed. -/
theorem iid_maximal {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (N : ℕ) {a : ℝ} (ha : 0 < a)
    (hdrift : N * |∫ x, f x ∂μ| ≤ a) :
    (Measure.infinitePi (fun _ : ℕ => μ))
      {w | ∃ k ≤ N, 2 * a ≤ |∑ i ∈ Finset.range k, f (w i)|} ≤
      ENNReal.ofReal (N * (∫ x, f x ^ 2 ∂μ) / a ^ 2) := by
  let b := ∫ x, f x ∂μ
  let Y : ℕ → (ℕ → X) → ℝ := fun i w => f (w i) - b
  have hm : Measurable (fun x => f x - b) := hf.sub_const b
  have hY : ∀ i, Measurable (Y i) := fun i => hm.comp (measurable_pi_apply i)
  have hbound : ∀ i w, ‖Y i w‖ ≤ C + |b| := fun i w =>
    (abs_sub _ _).trans (add_le_add (hb _) le_rfl)
  have hind : iIndepFun Y (Measure.infinitePi (fun _ : ℕ => μ)) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ x => f x - b) (fun _ => hm)
  have h2 : ∀ i, MemLp (Y i) 2 (Measure.infinitePi (fun _ : ℕ => μ)) := fun i =>
    MemLp.of_bound (hY i).aestronglyMeasurable _ (.of_forall (hbound i))
  have hf2 : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable C (.of_forall hb)
  have h0 i : ∫ w, Y i w ∂Measure.infinitePi (fun _ : ℕ => μ) = 0 := by
    rw [integral_iid_coordinate μ i hm, integral_sub (hf2.integrable one_le_two)
      (integrable_const _)]
    simp [b]
  refine (measure_mono ?_).trans
    ((MoT.Pf.S27_F1.kolmogorov hY hind h2 h0 ha N).trans ?_)
  · rintro w ⟨k, hk, hkw⟩
    refine ⟨k, hk, ?_⟩
    have hkb : |(k : ℝ) * b| ≤ a := by
      rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (abs_nonneg _)).trans hdrift
    have he : (∑ i ∈ Finset.range k, Y i w) =
        (∑ i ∈ Finset.range k, f (w i)) - k * b := by
      simp [Y, Finset.sum_sub_distrib]
    rw [he]
    have := abs_sub_abs_le_abs_sub (∑ i ∈ Finset.range k, f (w i)) (k * b)
    linarith
  · apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (sq_nonneg a)
    calc
      _ ≤ ∑ i ∈ Finset.range N, ∫ x, f x ^ 2 ∂μ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [integral_iid_coordinate μ i (hm.pow_const 2)]
        exact centered_second_le hf2
      _ = _ := by simp

end CriticalFK.P162
