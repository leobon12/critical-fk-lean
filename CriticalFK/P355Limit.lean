import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Exp

/-! P355: densities `D n` in `L²` with the products `∫ D n D k = exp((E n + E k - e n k)/2)` of the Cameron–Martin densities converge in `L²`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P355

theorem cauchy_of_iterated {X : Type*} [PseudoMetricSpace X] {u : ℕ → X}
    (h : ∀ δ > 0, ∀ᶠ n in atTop, ∀ᶠ k in atTop, dist (u n) (u k) < δ) : CauchySeq u := by
  refine Metric.cauchySeq_iff'.2 fun δ hδ => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (δ / 2) (half_pos hδ))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, h1, h2⟩ := ((hN n hn).and (hN N le_rfl)).exists
  calc dist (u n) (u N) ≤ dist (u n) (u k) + dist (u N) (u k) := dist_triangle_right _ _ _
    _ < δ := by linarith

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}

theorem inner_toLp {f g : Ω → ℝ} (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ ω, f ω * g ω ∂Q := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  rw [h1, h2]; simp [mul_comm]

/-- The limit of the densities, with the convergence of the integrals against functions in `L²`. -/
theorem density_limit {D : ℕ → Ω → ℝ} (hD : ∀ n, MemLp (D n) 2 Q) (hpos : ∀ n ω, 0 ≤ D n ω) {E : ℕ → ℝ} {e : ℕ → ℕ → ℝ}
    (hDD : ∀ n k, ∫ ω, D n ω * D k ω ∂Q = Real.exp ((E n + E k - e n k) / 2)) (he0 : ∀ n, e n n = 0) (he : ∀ n k, 0 ≤ e n k)
    (hE : CauchySeq E) (hc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ k in atTop, e n k < ε) :
    ∃ G : Ω → ℝ, MemLp G 2 Q ∧ (∀ᵐ ω ∂Q, 0 ≤ G ω) ∧
      ∀ u : Ω → ℝ, MemLp u 2 Q → Tendsto (fun n => ∫ ω, u ω * D n ω ∂Q) atTop (𝓝 (∫ ω, u ω * G ω ∂Q)) := by
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hE
  let d : ℕ → Lp ℝ 2 Q := fun n => (hD n).toLp (D n)
  have hdist : ∀ n k, dist (d n) (d k) ^ 2 = Real.exp (E n) + Real.exp (E k) - 2 * Real.exp ((E n + E k - e n k) / 2) := fun n k => by
    have h1 : ‖d n‖ ^ 2 = Real.exp (E n) := by
      rw [← real_inner_self_eq_norm_sq, inner_toLp, hDD, he0]; congr 1; ring
    have h2 : ‖d k‖ ^ 2 = Real.exp (E k) := by
      rw [← real_inner_self_eq_norm_sq, inner_toLp, hDD, he0]; congr 1; ring
    rw [dist_eq_norm, norm_sub_sq_real, h1, h2, inner_toLp, hDD]; ring
  have hF : Continuous fun p : ℝ × ℝ × ℝ => Real.exp p.1 + Real.exp p.2.1 - 2 * Real.exp ((p.1 + p.2.1 - p.2.2) / 2) := by fun_prop
  have hcau : CauchySeq d := by
    refine cauchy_of_iterated fun δ hδ => ?_
    have h0 : Real.exp a + Real.exp a - 2 * Real.exp ((a + a - 0) / 2) = 0 := by
      have : (a + a - 0) / 2 = a := by ring
      rw [this]; ring
    have h1 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (a, a, 0),
        Real.exp p.1 + Real.exp p.2.1 - 2 * Real.exp ((p.1 + p.2.1 - p.2.2) / 2) < δ ^ 2 :=
      hF.continuousAt.eventually (eventually_lt_nhds (by simp only [h0]; positivity))
    obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h2 : ∀ᶠ n in atTop, dist (E n) a < η := (Metric.tendsto_nhds.1 ha) η hη
    filter_upwards [h2, hc η hη] with n n1 n2
    filter_upwards [h2, n2] with k k1 k2
    have h3 := hb (E n, E k, e n k) (by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
      refine max_lt n1 (max_lt k1 ?_)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (he n k)]; exact k2)
    refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
    rw [hdist]; exact h3
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨G, Lp.memLp G, ?_, fun u hu => ?_⟩
  · obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
    have h1 : ∀ᵐ ω ∂Q, ∀ n, d n ω = D n ω := ae_all_iff.2 fun n => (hD n).coeFn_toLp
    filter_upwards [hns, h1] with ω w1 w2
    exact ge_of_tendsto' w1 fun n => by rw [w2]; exact hpos _ _
  · have h1 : Tendsto (fun n => inner ℝ (hu.toLp u) (d n)) atTop (𝓝 (inner ℝ (hu.toLp u) G)) := tendsto_const_nhds.inner hG
    have h2 : inner ℝ (hu.toLp u) G = ∫ ω, u ω * G ω ∂Q := by
      have := inner_toLp hu (Lp.memLp G)
      rwa [Lp.toLp_coeFn] at this
    rw [h2] at h1
    exact h1.congr fun n => inner_toLp hu (hD n)

end CriticalFK.P355
