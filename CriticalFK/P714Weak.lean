import CriticalFK.S09DefsComparison
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! One-sided closeness on closed sets and close total masses give close integrals. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P714
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem open_liminf {μ : ℕ → Measure X} {ν : Measure X} [∀ n, IsFiniteMeasure (μ n)]
    [IsFiniteMeasure ν] {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hm : ∀ n, |(μ n).real univ - ν.real univ| < e n)
    (h : ∀ n S, IsClosed S → μ n S ≤ ν (Metric.thickening (e n) S) + ENNReal.ofReal (e n))
    {G : Set X} (hG : IsOpen G) : ν G ≤ atTop.liminf (fun n => μ n G) := by
  have hc := hG.isClosed_compl
  have ht : Tendsto (fun n => ν.real (Metric.thickening (e n) Gᶜ)) atTop (𝓝 (ν.real Gᶜ)) := by
    have h1 := tendsto_measure_thickening_of_isClosed (μ := ν) (s := Gᶜ)
      ⟨1, one_pos, measure_ne_top _ _⟩ hc
    exact (ENNReal.tendsto_toReal (measure_ne_top ν Gᶜ)).comp
      (h1.comp (tendsto_nhdsWithin_iff.2 ⟨he0, Eventually.of_forall he⟩))
  have hlow (n : ℕ) : ν.real univ - 2 * e n - ν.real (Metric.thickening (e n) Gᶜ) ≤ (μ n).real G := by
    have h1 := ENNReal.toReal_mono (by finiteness) (h n Gᶜ hc)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (he n).le] at h1
    change (μ n).real Gᶜ ≤ ν.real _ + e n at h1
    have h2 := measureReal_add_measureReal_compl (μ := μ n) hG.measurableSet
    have h3 := (abs_lt.1 (hm n)).1
    linarith
  have hlim : Tendsto (fun n => ν.real univ - 2 * e n - ν.real (Metric.thickening (e n) Gᶜ))
      atTop (𝓝 (ν.real G)) := by
    have h2 := measureReal_add_measureReal_compl (μ := ν) hG.measurableSet
    have h1 := ((tendsto_const_nhds (x := ν.real univ)).sub (he0.const_mul 2)).sub ht
    convert h1 using 2
    linarith
  have hl := (ENNReal.tendsto_ofReal hlim).liminf_eq
  rw [ofReal_measureReal] at hl
  rw [← hl]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  rw [← ofReal_measureReal (μ := μ n)]
  exact ENNReal.ofReal_le_ofReal (hlow n)

theorem lower_integral {μ : ℕ → Measure X} {ν : Measure X} [∀ n, IsFiniteMeasure (μ n)]
    [IsFiniteMeasure ν] (h : ∀ G, IsOpen G → ν G ≤ atTop.liminf (fun n => μ n G))
    {f : X → ℝ} (hf : Continuous f) (h0 : 0 ≤ f) {C : ℝ} (hC : ∀ x, f x ≤ C) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∫ x, f x ∂ν - η < ∫ x, f x ∂μ n := by
  have hi (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact hC x)
  have hh := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hf h0 h
  have h1 (ρ : Measure X) [IsFiniteMeasure ρ] :
      ENNReal.ofReal (∫ x, f x ∂ρ) = ∫⁻ x, ENNReal.ofReal (f x) ∂ρ :=
    ofReal_integral_eq_lintegral_ofReal (hi ρ) (Eventually.of_forall h0)
  by_cases hp : ∫ x, f x ∂ν - η < 0
  · exact Eventually.of_forall fun n => hp.trans_le (integral_nonneg h0)
  push Not at hp
  have hlt : ENNReal.ofReal (∫ x, f x ∂ν - η) <
      atTop.liminf (fun n => ∫⁻ x, ENNReal.ofReal (f x) ∂μ n) := by
    refine lt_of_lt_of_le ?_ hh
    rw [← h1 ν]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp).2 (by linarith)
  filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
  rw [← h1 (μ n)] at hn
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp).1 hn

/-- One uniform tolerance for all finite measures. -/
theorem weak_tolerance (ν : Measure X) [IsFiniteMeasure ν] {f : X → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ μ : Measure X, IsFiniteMeasure μ → |μ.real univ - ν.real univ| < δ →
      (∀ S, IsClosed S → μ S ≤ ν (Metric.thickening δ S) + ENNReal.ofReal δ) →
      |∫ x, f x ∂μ - ∫ x, f x ∂ν| < η := by
  by_contra hcon
  push Not at hcon
  have he (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose μ hfin hm hS hbad using fun n : ℕ => hcon _ (he n)
  have hC0 (x : X) := abs_le.1 (hC x)
  have he0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ho : ∀ G, IsOpen G → ν G ≤ atTop.liminf (fun n => μ n G) :=
    fun G hG => open_liminf he he0 hm hS hG
  have hi (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  have e1 (ρ : Measure X) [IsFiniteMeasure ρ] : ∫ x, (f x + C) ∂ρ = ∫ x, f x ∂ρ + C * ρ.real univ := by
    rw [integral_add (hi ρ) (integrable_const C), integral_const, smul_eq_mul, mul_comm]
  have e2 (ρ : Measure X) [IsFiniteMeasure ρ] : ∫ x, (C - f x) ∂ρ = C * ρ.real univ - ∫ x, f x ∂ρ := by
    rw [integral_sub (integrable_const C) (hi ρ), integral_const, smul_eq_mul, mul_comm]
  have hmass : Tendsto (fun n => C * (μ n).real univ) atTop (𝓝 (C * ν.real univ)) := by
    apply Tendsto.const_mul
    apply tendsto_iff_dist_tendsto_zero.2
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact (hm n).le) he0
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨n, h1, h2, h3⟩ := ((lower_integral ho (f := fun x => f x + C) (by fun_prop)
      (fun x => by have := (hC0 x).1; change 0 ≤ f x + C; linarith) (C := 2 * C)
      (fun x => by have := (hC0 x).2; linarith) hη2).and
    ((lower_integral ho (f := fun x => C - f x) (by fun_prop)
      (fun x => by have := (hC0 x).2; change 0 ≤ C - f x; linarith) (C := 2 * C)
      (fun x => by have := (hC0 x).1; linarith) hη2).and
    (Metric.tendsto_nhds.1 hmass (η / 2) hη2))).exists
  rw [e1, e1] at h1
  rw [e2, e2] at h2
  rw [Real.dist_eq] at h3
  have h4 := abs_lt.1 h3
  refine absurd (hbad n) (not_le.2 (abs_lt.2 ⟨?_, ?_⟩)) <;> linarith

#print axioms weak_tolerance
end CriticalFK.P714
