import CriticalFK.P99Raw
import IGBlueprint.Lib.N40_1FinCInf

/-! P850, 2: integrals of continuously convergent functions on the open disk against weakly convergent finite measures. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
open IGBlueprint.Lib.N40_1Fin (CV)
namespace CriticalFK.P850

/-- A cutoff of the open disk. -/
def cut (k : ℕ) (z : ℂ) : ℝ := max 0 (min 1 (k * (1 - ‖z‖) - 1))

theorem cut_cont (k : ℕ) : Continuous (cut k) := by unfold cut; fun_prop
theorem cut_nonneg (k : ℕ) (z : ℂ) : 0 ≤ cut k z := le_max_left _ _
theorem cut_le (k : ℕ) (z : ℂ) : cut k z ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cut_zero {k : ℕ} {z : ℂ} (h : (k : ℝ) * (1 - ‖z‖) ≤ 1) : cut k z = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem cut_lim {z : ℂ} (hz : ‖z‖ < 1) : Tendsto (fun k => cut k z) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / (1 - ‖z‖))
  have h0 : 0 < 1 - ‖z‖ := by linarith
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have h1 : (2 : ℝ) ≤ k * (1 - ‖z‖) := by
    have h2 : 2 / (1 - ‖z‖) ≤ k := hN.trans (by exact_mod_cast hk)
    rwa [div_le_iff₀ h0] at h2
  unfold cut
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

def cutB (k : ℕ) : ℂ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (cut k) (cut_cont k) 1 fun z => by
  rw [Real.norm_eq_abs, abs_of_nonneg (cut_nonneg k z)]; exact cut_le k z

theorem int_of (μ : Measure ℂ) [IsFiniteMeasure μ] {G : ℂ → ℝ} (mG : Measurable G) (h : ∀ z, G z ∈ Icc (0 : ℝ) 1) : Integrable G μ :=
  Integrable.of_bound mG.aestronglyMeasurable 1 (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h z).1]; exact (h z).2)

/-- What the cutoff loses. -/
theorem cut_err (k : ℕ) (μ : Measure ℂ) [IsFiniteMeasure μ] {G : ℂ → ℝ} (mG : Measurable G) (h : ∀ z, G z ∈ Icc (0 : ℝ) 1) :
    |∫ z, G z ∂μ - ∫ z, cut k z * G z ∂μ| ≤ μ.real univ - ∫ z, cut k z ∂μ := by
  have i1 := int_of μ mG h
  have ic : Integrable (cut k) μ := int_of μ (cut_cont k).measurable fun z => ⟨cut_nonneg k z, cut_le k z⟩
  have i2 : Integrable (fun z => cut k z * G z) μ := int_of μ ((cut_cont k).measurable.mul mG) fun z =>
    ⟨mul_nonneg (cut_nonneg k z) (h z).1, mul_le_one₀ (cut_le k z) (h z).1 (h z).2⟩
  have e : μ.real univ - ∫ z, cut k z ∂μ = ∫ z, (1 - cut k z) ∂μ := by
    rw [integral_sub (integrable_const _) ic]; simp
  rw [← integral_sub i1 i2, e]
  refine (abs_integral_le_integral_abs).trans (integral_mono (i1.sub i2).abs ((integrable_const _).sub ic) fun z => ?_)
  show |G z - cut k z * G z| ≤ 1 - cut k z
  have h1 := cut_le k z
  rw [show G z - cut k z * G z = (1 - cut k z) * G z by ring, abs_of_nonneg (mul_nonneg (by linarith) (h z).1)]
  exact mul_le_of_le_one_right (by linarith) (h z).2

theorem cut_mul_cont (k : ℕ) {G : ℂ → ℝ} (hG : ContinuousOn G (Metric.ball 0 1)) : Continuous fun z => cut k z * G z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · exact (cut_cont k).continuousAt.mul (hG.continuousAt (Metric.isOpen_ball.mem_nhds hz))
  · have hz' : (k : ℝ) * (1 - ‖z‖) < 1 := by
      have : 1 ≤ ‖z‖ := by simpa using hz
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have ho : IsOpen {w : ℂ | (k : ℝ) * (1 - ‖w‖) < 1} := isOpen_lt (by fun_prop) continuous_const
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [ho.mem_nhds hz'] with w hw
    rw [cut_zero (le_of_lt hw), zero_mul]

/-- **Continuous convergence on the open disk, weak convergence of the measures, no mass of the limit outside.** -/
theorem weak_open {m : ℕ → FiniteMeasure ℂ} {μ : FiniteMeasure ℂ} (hm : Tendsto m atTop (𝓝 μ)) {G : ℕ → ℂ → ℝ} {G₀ : ℂ → ℝ}
    (mG : ∀ n, Measurable (G n)) (mG₀ : Measurable G₀) (h : ∀ n z, G n z ∈ Icc (0 : ℝ) 1) (h₀ : ∀ z, G₀ z ∈ Icc (0 : ℝ) 1)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ < 1) (hc : CV (Metric.ball 0 1) G G₀) :
    Tendsto (fun n => ∫ z, G n z ∂(m n : Measure ℂ)) atTop (𝓝 (∫ z, G₀ z ∂(μ : Measure ℂ))) := by
  have hw := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hm
  have hmass : Tendsto (fun n => (m n : Measure ℂ).real univ) atTop (𝓝 ((μ : Measure ℂ).real univ)) := by
    simpa using hw (BoundedContinuousFunction.const ℂ (1 : ℝ))
  have hcut : Tendsto (fun k => ∫ z, cut k z ∂(μ : Measure ℂ)) atTop (𝓝 ((μ : Measure ℂ).real univ)) := by
    have h1 : Tendsto (fun k => ∫ z, cut k z ∂(μ : Measure ℂ)) atTop (𝓝 (∫ _, (1 : ℝ) ∂(μ : Measure ℂ))) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => (cut_cont k).aestronglyMeasurable) (integrable_const _)
        (fun k => ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (cut_nonneg k z)]; exact cut_le k z)
        (hμ.mono fun z hz => cut_lim hz)
    simpa using h1
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set M := (μ : Measure ℂ).real univ with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hcut (ε / 8) (by linarith)).exists
  rw [Real.dist_eq, abs_lt] at hk
  have hG₀ := hc.continuousOn Metric.isOpen_ball
  let g : ℂ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => cut k z * G₀ z) (cut_mul_cont k hG₀) 1 fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cut_nonneg k z) (h₀ z).1)]
    exact mul_le_one₀ (cut_le k z) (h₀ z).1 (h₀ z).2
  have hu : ∀ᶠ n in atTop, ∀ z, |cut k z * G n z - cut k z * G₀ z| ≤ ε / (8 * (M + 1)) := by
    have hK : Metric.closedBall (0 : ℂ) (1 - 1 / (k + 1)) ⊆ Metric.ball 0 1 :=
      Metric.closedBall_subset_ball (by have : (0 : ℝ) < 1 / (k + 1) := by positivity
                                        linarith)
    have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).1 (hc.tluo Metric.isOpen_ball) _ hK
      (isCompact_closedBall _ _)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 (ε / (8 * (M + 1))) (by positivity)] with n hn z
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) (1 - 1 / (k + 1))
    · have h2 := (hn z hz).le
      rw [Real.dist_eq, abs_sub_comm] at h2
      rw [← mul_sub, abs_mul, abs_of_nonneg (cut_nonneg k z)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le k z)).trans h2
    · have h2 : (k : ℝ) * (1 - ‖z‖) ≤ 1 := by
        have h3 : 1 - 1 / ((k : ℝ) + 1) < ‖z‖ := by simpa using hz
        have h4 : (k : ℝ) * (1 / (k + 1)) ≤ 1 := by
          rw [mul_one_div]; exact div_le_one_of_le₀ (by linarith) (by positivity)
        have h5 : (k : ℝ) * (1 - ‖z‖) ≤ k * (1 / (k + 1)) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
        linarith
      rw [cut_zero h2]; simp; positivity
  filter_upwards [hu, Metric.tendsto_nhds.1 (hw g) (ε / 8) (by linarith), Metric.tendsto_nhds.1 (hw (cutB k)) (ε / 8) (by linarith),
    Metric.tendsto_nhds.1 hmass (ε / 8) (by linarith), Metric.tendsto_nhds.1 hmass 1 one_pos] with n a1 a2 a3 a4 a5
  rw [Real.dist_eq, abs_lt] at a2 a3 a4 a5 ⊢
  change -(ε / 8) < ∫ z, cut k z * G₀ z ∂(m n : Measure ℂ) - ∫ z, cut k z * G₀ z ∂(μ : Measure ℂ) ∧
    ∫ z, cut k z * G₀ z ∂(m n : Measure ℂ) - ∫ z, cut k z * G₀ z ∂(μ : Measure ℂ) < ε / 8 at a2
  change -(ε / 8) < ∫ z, cut k z ∂(m n : Measure ℂ) - ∫ z, cut k z ∂(μ : Measure ℂ) ∧
    ∫ z, cut k z ∂(m n : Measure ℂ) - ∫ z, cut k z ∂(μ : Measure ℂ) < ε / 8 at a3
  have b1 := abs_le.1 (cut_err k (m n : Measure ℂ) (mG n) (h n))
  have b2 := abs_le.1 (cut_err k (μ : Measure ℂ) mG₀ h₀)
  have b3 : |∫ z, cut k z * G n z ∂(m n : Measure ℂ) - ∫ z, cut k z * G₀ z ∂(m n : Measure ℂ)| ≤ ε / 8 := by
    have j : ∀ {G : ℂ → ℝ}, Measurable G → (∀ z, G z ∈ Icc (0 : ℝ) 1) → Integrable (fun z => cut k z * G z) (m n : Measure ℂ) :=
      fun mG h => int_of _ ((cut_cont k).measurable.mul mG) fun z => ⟨mul_nonneg (cut_nonneg k z) (h z).1, mul_le_one₀ (cut_le k z) (h z).1 (h z).2⟩
    rw [← integral_sub (j (mG n) (h n)) (j mG₀ h₀)]
    have h1 := norm_integral_le_of_norm_le_const (μ := (m n : Measure ℂ)) (f := fun z => cut k z * G n z - cut k z * G₀ z)
      (C := ε / (8 * (M + 1))) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact a1 z)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    have h2 : (m n : Measure ℂ).real univ ≤ M + 1 := by linarith [a5.2]
    calc _ ≤ ε / (8 * (M + 1)) * (M + 1) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ε / 8 := by field_simp
  rw [abs_le] at b3
  constructor <;> linarith [a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

end CriticalFK.P850
