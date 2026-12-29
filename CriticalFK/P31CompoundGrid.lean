import CriticalFK.P31CompoundWindows
import CriticalFK.P31ExponentialGrid

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

theorem compound_grid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure JumpSpace} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod μ) P)
    (hm : Measurable N) {f : ℝ → ℝ} (hf : Measurable f)
    {b : ℝ} (hb : ∀ x, |f x| ≤ b) (h : ℝ≥0) (K : ℕ) (u : ℝ) :
    P {ω | ∃ k ≤ K, u ≤ ∑ j ∈ Finset.range k,
      (windowSum f (N ω) ((j : ℝ≥0) * h) ((j + 1 : ℕ) * h) -
        h * ∫ x, f x ∂μ)} ≤
      ENNReal.ofReal (Real.exp (K * (h *
        ∫ x, (Real.exp (f x) - 1 - f x) ∂μ) - u)) := by
  have := MoT.POIA.isProbabilityMeasure hN
  let I : ℕ → Set ℝ≥0 := fun j => Ioc ((j : ℝ≥0) * h) ((j + 1 : ℕ) * h)
  let A : ℕ → Set JumpSpace := fun j => I j ×ˢ univ
  let C : ℝ := ∫ x, (Real.exp (f x) - 1 - f x) ∂μ
  let Y : ℕ → Ω → ℝ := fun j ω =>
    windowSum f (N ω) ((j : ℝ≥0) * h) ((j + 1 : ℕ) * h) - h * ∫ x, f x ∂μ
  have hAm : ∀ j, MeasurableSet (A j) := fun _ => measurableSet_Ioc.prod .univ
  have hmono : Monotone fun j : ℕ => (j : ℝ≥0) * h :=
    fun _ _ hij => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact Disjoint.set_prod_left (hmono.pairwise_disjoint_on_Ioc_succ hij) _ _
  have hY : ∀ j, Measurable (Y j) := fun j =>
    ((measurable_windowSum hf _ _).comp hm).sub_const _
  have hi : iIndepFun Y P :=
    (MoT.POIA.iIndepFun_restrict hN hm.aemeasurable hAm hd).comp
      (fun _ ν => poissonSum (fun z => f z.2) ν - h * ∫ x, f x ∂μ)
      (fun _ => (measurable_poissonSum (hf.comp measurable_snd)).sub_const _)
  have he : ∀ j, (∫⁻ ω, ENNReal.ofReal (Real.exp (Y j ω)) ∂P) =
      ENNReal.ofReal (Real.exp (h * C)) := by
    intro j
    have ht : ((j + 1 : ℕ) : ℝ≥0) * h - (j : ℝ≥0) * h = h := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_tsub_cancel_left]
    simpa only [ht] using window_centered_exp hN hm hf hb
      ((j : ℝ≥0) * h) ((j + 1 : ℕ) * h)
  have h1 : ∀ j, 1 ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (Y j ω)) ∂P := by
    intro j
    rw [he]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      (Real.one_le_exp (mul_nonneg h.coe_nonneg (cumulant_nonneg (μ := μ) f)))
  have hE : (∫⁻ ω, ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range K, Y j ω)) ∂P) =
      ENNReal.ofReal (Real.exp (K * (h * C))) := by
    simp_rw [ofReal_exp_sum]
    have hprod := lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range K) _
      (hi.comp (fun _ y => ENNReal.ofReal (Real.exp y))
        (fun _ => Real.measurable_exp.ennreal_ofReal))
      (fun j => (Real.measurable_exp.comp (hY j)).ennreal_ofReal)
    simp only [Function.comp_apply] at hprod
    rw [hprod]
    simp_rw [he]
    rw [← ofReal_exp_sum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact exponential_grid hY hi h1 u (K * (h * C)) K hE.le

end CriticalFK.P31
