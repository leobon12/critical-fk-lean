import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! P454, step 4: finite measures on `[0,1]²` and their moments: convergence, uniqueness, existence of a limit. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction Polynomial
namespace CriticalFK.P454

/-- Concentrated on the closed unit square. -/
def OnSq (ρ : Measure (ℝ × ℝ)) : Prop := ∀ᵐ p ∂ρ, p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1

lemma tendsto_of_approx {x : ℕ → ℝ} {l : ℝ}
    (h : ∀ ε > 0, ∃ (y : ℕ → ℝ) (m : ℝ), Tendsto y atTop (𝓝 m) ∧ (∀ k, |x k - y k| ≤ ε) ∧ |l - m| ≤ ε) :
    Tendsto x atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, m, hy, h1, h2⟩ := h (ε / 4) (by linarith)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy (ε / 4) (by linarith)
  refine ⟨N, fun k hk => ?_⟩
  have h3 := hN k hk
  have h4 := h1 k
  rw [Real.dist_eq] at h3 ⊢
  have e : x k - l = (x k - y k) + (y k - m) - (l - m) := by ring
  rw [e]
  calc _ ≤ |x k - y k| + |y k - m| + |l - m| := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

lemma bound_on {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) : ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩

lemma int_poly {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ] (h : OnSq ρ) (P Q : ℝ[X]) :
    ∫ p, P.eval p.1 * Q.eval p.2 ∂ρ = ∑ i ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (Q.natDegree + 1),
      P.coeff i * Q.coeff j * ∫ p, p.1 ^ i * p.2 ^ j ∂ρ := by
  have hi (i j : ℕ) : Integrable (fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ j) ρ := by
    refine Integrable.of_bound (C := 1) (by fun_prop) (h.mono fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hp.1.1 _) (pow_nonneg hp.2.1 _))]
    exact (mul_le_mul (pow_le_one₀ hp.1.1 hp.1.2) (pow_le_one₀ hp.2.1 hp.2.2) (pow_nonneg hp.2.1 _) zero_le_one).trans_eq (one_mul 1)
  have e : (fun p : ℝ × ℝ => P.eval p.1 * Q.eval p.2) = fun p => ∑ i ∈ Finset.range (P.natDegree + 1),
      ∑ j ∈ Finset.range (Q.natDegree + 1), P.coeff i * Q.coeff j * (p.1 ^ i * p.2 ^ j) := by
    funext p
    rw [P.eval_eq_sum_range, Q.eval_eq_sum_range, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

lemma int_cont {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ] (h : OnSq ρ) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) : Integrable (fun p => f p.1 * g p.2) ρ := by
  obtain ⟨C, hC, hC'⟩ := bound_on hf
  obtain ⟨D, hD, hD'⟩ := bound_on hg
  have hc : ContinuousOn (fun p : ℝ × ℝ => f p.1 * g p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    (hf.comp continuousOn_fst fun p hp => hp.1).mul (hg.comp continuousOn_snd fun p hp => hp.2)
  have hr : ρ.restrict (Icc 0 1 ×ˢ Icc 0 1) = ρ := Measure.restrict_eq_self_of_ae_mem h
  refine Integrable.of_bound (C := C * D) ?_ (h.mono fun p hp => ?_)
  · rw [← hr]; exact hc.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  · rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hC' _ hp.1) (hD' _ hp.2) (abs_nonneg _) hC

/-- Convergence of the moments gives convergence for products of continuous functions. -/
theorem sq_conv {ρ : ℕ → Measure (ℝ × ℝ)} {ρ' : Measure (ℝ × ℝ)} [∀ k, IsFiniteMeasure (ρ k)] [IsFiniteMeasure ρ']
    (h : ∀ k, OnSq (ρ k)) (h' : OnSq ρ')
    (hm : ∀ i j : ℕ, Tendsto (fun k => ∫ p, p.1 ^ i * p.2 ^ j ∂ρ k) atTop (𝓝 (∫ p, p.1 ^ i * p.2 ^ j ∂ρ')))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun k => ∫ p, f p.1 * g p.2 ∂ρ k) atTop (𝓝 (∫ p, f p.1 * g p.2 ∂ρ')) := by
  obtain ⟨C, hC, hC'⟩ := bound_on hf
  obtain ⟨D, hD, hD'⟩ := bound_on hg
  have h0 := hm 0 0
  simp only [pow_zero, mul_one, integral_const, smul_eq_mul] at h0
  obtain ⟨M, hM⟩ := h0.bddAbove_range
  have hMk (k : ℕ) : (ρ k).real univ ≤ M := hM ⟨k, rfl⟩
  have hM0 : 0 ≤ M := measureReal_nonneg.trans (hMk 0)
  set M' := max M (ρ'.real univ)
  have hM' : 0 ≤ M' := hM0.trans (le_max_left _ _)
  refine tendsto_of_approx fun ε hε => ?_
  set δ := min 1 (ε / ((C + D + 1) * (M' + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf δ hδ
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg δ hδ
  have key (m : Measure (ℝ × ℝ)) [IsFiniteMeasure m] (hs : OnSq m) (hmM : m.real univ ≤ M') :
      |∫ p, f p.1 * g p.2 ∂m - ∫ p, P.eval p.1 * Q.eval p.2 ∂m| ≤ ε := by
    rw [← integral_sub (int_cont hs hf hg) (int_cont hs P.continuous.continuousOn Q.continuous.continuousOn)]
    have hb : ∀ᵐ p ∂m, ‖f p.1 * g p.2 - P.eval p.1 * Q.eval p.2‖ ≤ (C + D + 1) * δ := by
      filter_upwards [hs] with p hp
      have h1 := (hP _ hp.1).le
      have h2 := (hQ _ hp.2).le
      have h3 := hC' _ hp.1
      have h4 := hD' _ hp.2
      have e : f p.1 * g p.2 - P.eval p.1 * Q.eval p.2 =
          -(f p.1 * (Q.eval p.2 - g p.2)) - ((P.eval p.1 - f p.1) * g p.2 + (P.eval p.1 - f p.1) * (Q.eval p.2 - g p.2)) := by
        ring
      have h5 : |f p.1 * (Q.eval p.2 - g p.2)| ≤ C * δ := by
        rw [abs_mul]; exact mul_le_mul h3 h2 (abs_nonneg _) hC
      have h6 : |(P.eval p.1 - f p.1) * g p.2| ≤ δ * D := by
        rw [abs_mul]; exact mul_le_mul h1 h4 (abs_nonneg _) hδ.le
      have h7 : |(P.eval p.1 - f p.1) * (Q.eval p.2 - g p.2)| ≤ δ * 1 := by
        rw [abs_mul]; exact mul_le_mul h1 (h2.trans (min_le_left _ _)) (abs_nonneg _) hδ.le
      rw [Real.norm_eq_abs, e, abs_le]
      rw [abs_le] at h5 h6 h7
      constructor <;> nlinarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]
    refine (norm_integral_le_of_norm_le_const hb).trans ?_
    have h1 : δ ≤ ε / ((C + D + 1) * (M' + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    calc (C + D + 1) * δ * m.real univ ≤ (C + D + 1) * δ * (M' + 1) := by gcongr; linarith
      _ ≤ ε := by linarith
  refine ⟨fun k => ∫ p, P.eval p.1 * Q.eval p.2 ∂ρ k, ∫ p, P.eval p.1 * Q.eval p.2 ∂ρ', ?_,
    fun k => key _ (h k) ((hMk k).trans (le_max_left _ _)), key _ h' (le_max_right _ _)⟩
  simp only [int_poly (h _), int_poly h']
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hm i j).const_mul _

/-- **Uniqueness** by the moments. -/
theorem sq_uniq {ρ ρ' : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ] [IsFiniteMeasure ρ'] (h : OnSq ρ) (h' : OnSq ρ')
    (hm : ∀ i j : ℕ, ∫ p, p.1 ^ i * p.2 ^ j ∂ρ = ∫ p, p.1 ^ i * p.2 ^ j ∂ρ') : ρ = ρ' := by
  have key (f g : ℝ →ᵇ ℝ) : ∫ p, f p.1 * g p.2 ∂ρ = ∫ p, f p.1 * g p.2 ∂ρ' :=
    tendsto_nhds_unique tendsto_const_nhds (sq_conv (ρ := fun _ => ρ) (fun _ => h) h'
      (fun i j => by simp only [hm]; exact tendsto_const_nhds) f.continuous.continuousOn g.continuous.continuousOn)
  exact Measure.ext_of_integral_mul_boundedContinuousFunction key

end CriticalFK.P454
