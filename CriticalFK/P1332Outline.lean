import CriticalFK.P1297Plan
import CriticalFK.P1298Ratio

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1332
open I01 P1297 P1298

/-- Approximation by Cauchy sequences, with an eventual uniform error. -/
theorem cauchy_of_approximations (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
    (hv : ∀ m, CauchySeq (v m))
    (h : ∀ ε : ℝ, 0 < ε → ∃ m, ∀ᶠ j in atTop, |u j - v m j| < ε) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hv m) (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hm
  refine ⟨max N M, fun i hi j hj => ?_⟩
  have h1 := hM i ((le_max_right _ _).trans hi)
  have h2 := hM j ((le_max_right _ _).trans hj)
  have h3 := hN i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)
  rw [Real.dist_eq] at h3 ⊢
  have h4 : |u i - u j| ≤ |u i - v m i| + |v m i - v m j| + |v m j - u j| := by
    calc _ = |(u i - v m i) + (v m i - v m j) + (v m j - u j)| := by congr 1; ring
         _ ≤ _ := (abs_add_le ((u i - v m i) + (v m i - v m j)) (v m j - u j)).trans
           (add_le_add (abs_add_le (u i - v m i) (v m i - v m j)) le_rfl)
  rw [abs_sub_comm (v m j)] at h4
  linarith

/-- The exact cut-off conditional mean, retaining the private block tapes. -/
def localizedMean (c : FiniteChartCode) (m : ℕ) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (f : ScalarRecord c →ᵇ ℝ) : ℝ :=
  ∫ t, (∫ n, f (scalarRecord c (recordOf c P r ((t.1,n),t.2))) *
      durationCut c m (macroOf c P (t.1,n)) ∂nuisanceLaw c P t.1) /
    kernelMean c P t.1 (durationCut c m) ∂blockTapeLaw c P

/-- Missing mass of the cut-off under the original, normalized completion law. -/
def cutoffError (c : FiniteChartCode) (m : ℕ) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) : ℝ :=
  ∫ e, (1 - durationCut c m e.1) ∂completedRecordLaw c P r

/-- The two distinct analytic obligations in the scalar identification argument. -/
theorem Gap3_outline
    (ha : OnBlockCharts fun p F _ c =>
      ∀ (m : ℕ) (f : ScalarRecord c →ᵇ ℝ),
        CauchySeq (fun j => localizedMean c m (p.scale j) (F j c) f))
    (hb : OnBlockCharts fun p F _ c =>
      ∀ ε : ℝ, 0 < ε → ∃ m, ∀ᶠ j in atTop, cutoffError c m (p.scale j) (F j c) < ε)
    (he : ∀ (c : FiniteChartCode) (m : ℕ) (P : ℝ)
      (r : (b : Fin c.blocks) → LocalReading c b), (∀ b, Measurable (r b)) →
      ∀ f : ScalarRecord c →ᵇ ℝ,
        |(∫ e, f e ∂scalarRecordLaw c P r) - localizedMean c m P r f| ≤
          2 * ‖f‖ * cutoffError c m P r) : P1297.Gap3 := by
  intro Ω _ p F L hex c hc f
  apply cauchy_of_approximations _ _ (fun m => ha Ω p F L hex c hc m f)
  intro ε hε
  obtain ⟨m, hm⟩ := hb Ω p F L hex c hc (ε / (2 * ‖f‖ + 1)) (by positivity)
  refine ⟨m, hm.mono fun j hj => ?_⟩
  have h := he c m (p.scale j) (F j c) (hex.2.1.1 j c) f
  have hden : 0 < 2 * ‖f‖ + 1 := by positivity
  have hq : 0 < ε / (2 * ‖f‖ + 1) := by positivity
  have hb' := mul_le_mul_of_nonneg_left hj.le (show 0 ≤ 2 * ‖f‖ by positivity)
  have hx : (2 * ‖f‖ + 1) * (ε / (2 * ‖f‖ + 1)) = ε :=
    mul_div_cancel₀ _ hden.ne'
  linarith

end CriticalFK.P1332
