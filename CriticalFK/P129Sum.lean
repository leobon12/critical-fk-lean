import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Probability.Distributions.Gaussian.Real

/-! P129: the chain sum on the good events, and moments from the exponential-in-barrier tail. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P129

/-- The constant of the band sum. -/
def bandSum (A c : ℝ) : ℝ := ∑' J : ℕ, A * ((J : ℝ) + 2) ^ 4 * Real.exp (-c * J)

theorem bandSum_summable (A : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable fun J : ℕ => A * ((J : ℝ) + 2) ^ 4 * Real.exp (-c * J) := by
  have h (k : ℕ) : Summable fun J : ℕ => (J : ℝ) ^ k * Real.exp (-c * J) := by
    have := Real.summable_pow_mul_exp_neg_nat_mul k hc
    simpa using this
  have e : (fun J : ℕ => A * ((J : ℝ) + 2) ^ 4 * Real.exp (-c * J)) = fun J : ℕ =>
      A * ((J : ℝ) ^ 4 * Real.exp (-c * J)) + 8 * A * ((J : ℝ) ^ 3 * Real.exp (-c * J)) +
      24 * A * ((J : ℝ) ^ 2 * Real.exp (-c * J)) + 32 * A * ((J : ℝ) ^ 1 * Real.exp (-c * J)) +
      16 * A * ((J : ℝ) ^ 0 * Real.exp (-c * J)) := by
    funext J; ring
  rw [e]
  exact ((((h 4).mul_left _).add ((h 3).mul_left _)).add ((h 2).mul_left _)).add
    ((h 1).mul_left _) |>.add ((h 0).mul_left _)

/-- Bounded visits to all bands make the exponential sum bounded. -/
theorem sum_exp_le {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n)
    (hN : ∀ J : ℕ, 1 ≤ J →
      (∑' n : ℕ, if v n ∈ Icc (0 : ℝ) J then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (A * ((J : ℝ) + 1) ^ 4)) :
    ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * v n)) ≤ ENNReal.ofReal (bandSum A c) := by
  have h1 : ∀ n, ENNReal.ofReal (Real.exp (-c * v n)) ≤ ∑' J : ℕ,
      (if v n ∈ Icc (0 : ℝ) ((J + 1 : ℕ) : ℝ) then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (Real.exp (-c * J)) := by
    intro n
    refine le_trans ?_ (ENNReal.le_tsum ⌊v n⌋₊)
    have h2 : v n ∈ Icc (0 : ℝ) ((⌊v n⌋₊ + 1 : ℕ) : ℝ) :=
      ⟨hv n, by push_cast; exact (Nat.lt_floor_add_one _).le⟩
    rw [ite_eq_left h2, one_mul]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have := Nat.floor_le (hv n)
    nlinarith
  calc _ ≤ ∑' n : ℕ, ∑' J : ℕ, (if v n ∈ Icc (0 : ℝ) ((J + 1 : ℕ) : ℝ) then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (Real.exp (-c * J)) := ENNReal.tsum_le_tsum h1
    _ = ∑' J : ℕ, (∑' n : ℕ, if v n ∈ Icc (0 : ℝ) ((J + 1 : ℕ) : ℝ) then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (Real.exp (-c * J)) := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun J => ENNReal.tsum_mul_right
    _ ≤ ∑' J : ℕ, ENNReal.ofReal (A * ((J : ℝ) + 2) ^ 4 * Real.exp (-c * J)) := by
      refine ENNReal.tsum_le_tsum fun J => ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left ?_ _
      refine (hN (J + 1) (by omega)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      push_cast; ring
    _ = _ := by
      rw [bandSum, ENNReal.ofReal_tsum_of_nonneg (fun J => by positivity) (bandSum_summable A hc)]

/-- Moments from the exponential-in-barrier tail, below the threshold `q d < 1`, with a bound
which depends on the constants only. -/
theorem moment_of_tail {d C b q : ℝ} (hd : 0 < d) (hC : 0 < C) (hb : 0 ≤ b) (hq : 0 < q)
    (hqd : q * d < 1) : ∃ B > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Y : Ω → ℝ≥0∞), AEMeasurable Y P →
      (∀ y ≥ 1, P {ω | ENNReal.ofReal (C * Real.exp (d * y)) < Y ω} ≤
        ENNReal.ofReal (C * (1 + y) ^ b * Real.exp (-y))) →
      ∫⁻ ω, Y ω ^ q ∂P ≤ ENNReal.ofReal B := by
  let a : ℕ → ℝ := fun n => (C * Real.exp (d * (n + 2))) ^ q *
    (C * (2 + (n : ℝ)) ^ b * Real.exp (-(n + 1)))
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  have hsum : Summable a := by
    obtain ⟨m, hm⟩ := exists_nat_ge b
    have hc : 0 < 1 - q * d := by linarith
    have hS : Summable fun n : ℕ => ((n : ℝ) + 2) ^ m * Real.exp (-(1 - q * d) * ((n : ℝ) + 2)) := by
      have := (summable_nat_add_iff 2).mpr (Real.summable_pow_mul_exp_neg_nat_mul m hc)
      simpa using this
    refine Summable.of_nonneg_of_le ha0 (fun n => ?_) (hS.mul_left (C ^ q * C * Real.exp 1))
    have h1 : (C * Real.exp (d * (n + 2))) ^ q = C ^ q * Real.exp (q * d * (n + 2)) := by
      rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    have h2 : (2 + (n : ℝ)) ^ b ≤ ((n : ℝ) + 2) ^ m := by
      rw [add_comm, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hm
    have h3 : Real.exp (q * d * (n + 2)) * Real.exp (-((n : ℝ) + 1)) =
        Real.exp 1 * Real.exp (-(1 - q * d) * ((n : ℝ) + 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc a n = C ^ q * C * (2 + (n : ℝ)) ^ b *
          (Real.exp (q * d * (n + 2)) * Real.exp (-((n : ℝ) + 1))) := by
            simp only [a]; rw [h1]; ring
      _ ≤ C ^ q * C * ((n : ℝ) + 2) ^ m *
          (Real.exp (q * d * (n + 2)) * Real.exp (-((n : ℝ) + 1))) := by gcongr
      _ = _ := by rw [h3]; ring
  let b₀ : ℝ := (C * Real.exp d) ^ q
  refine ⟨b₀ + ∑' n, a n, add_pos_of_pos_of_nonneg (by positivity) (tsum_nonneg ha0), ?_⟩
  intro Ω _ P _ Y hY ht
  let t : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (C * Real.exp (d * (n + 1)))
  have htop : Tendsto t atTop (𝓝 ⊤) := by
    refine ENNReal.tendsto_ofReal_atTop.comp (Tendsto.const_mul_atTop hC ?_)
    refine Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hd ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hfin : ∀ᵐ ω ∂P, Y ω < ⊤ := by
    have h0 : P {ω | Y ω = ⊤} = 0 := by
      have hle : ∀ n : ℕ, P {ω | Y ω = ⊤} ≤
          ENNReal.ofReal (C * (1 + ((n : ℝ) + 1)) ^ b * Real.exp (-((n : ℝ) + 1))) := by
        intro n
        refine (measure_mono fun ω hω => ?_).trans (ht (n + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        have hω : Y ω = ⊤ := hω
        simp only [mem_ofPred_eq, hω, ENNReal.ofReal_lt_top]
      have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
          (C * (1 + ((n : ℝ) + 1)) ^ b * Real.exp (-((n : ℝ) + 1)))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b 1 one_pos).comp
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
        have h2 := h1.const_mul (C * Real.exp 1)
        rw [mul_zero] at h2
        refine h2.congr fun n => ?_
        simp only [Function.comp]
        have : Real.exp (-((n : ℝ) + 1)) = Real.exp 1 * Real.exp (-1 * ((n : ℝ) + 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this, show 1 + ((n : ℝ) + 1) = (n : ℝ) + 2 by ring]; ring
      exact le_antisymm (ge_of_tendsto' hlim hle) bot_le
    filter_upwards [compl_mem_ae_iff.mpr h0] with ω hω
    exact lt_top_iff_ne_top.mpr hω
  have hpt : ∀ᵐ ω ∂P, Y ω ^ q ≤ ENNReal.ofReal b₀ + ∑' n : ℕ,
      {ω | t n < Y ω}.indicator (fun _ => t (n + 1) ^ q) ω := by
    filter_upwards [hfin] with ω hω
    by_cases h0 : Y ω ≤ t 0
    · refine le_add_right ?_
      have := ENNReal.rpow_le_rpow h0 hq.le
      refine this.trans (le_of_eq ?_)
      simp only [t, b₀]
      rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
      simp
    · have hex : ∃ n, Y ω ≤ t n := ((htop.eventually (lt_mem_nhds hω)).exists).imp fun _ h => h.le
      obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun h => h0 ?_
        simpa [h] using Nat.find_spec hex
      have hlt : t m < Y ω := not_le.mp (Nat.find_min hex (by omega))
      have hle : Y ω ≤ t (m + 1) := hm ▸ Nat.find_spec hex
      refine le_add_left ((ENNReal.rpow_le_rpow hle hq.le).trans ?_)
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum m)
      exact (indicator_of_mem (s := {ω | t m < Y ω}) hlt (fun _ => t (m + 1) ^ q)).symm
  refine (lintegral_mono_ae hpt).trans ?_
  have hms : ∀ n, NullMeasurableSet {ω | t n < Y ω} P := fun n =>
    nullMeasurableSet_lt aemeasurable_const hY
  rw [lintegral_add_left measurable_const, lintegral_tsum fun n =>
    ((aemeasurable_const (b := t (n + 1) ^ q)).indicator₀ (hms n))]
  rw [ENNReal.ofReal_add (by positivity) (tsum_nonneg ha0), ENNReal.ofReal_tsum_of_nonneg ha0 hsum]
  refine add_le_add (by simp) (ENNReal.tsum_le_tsum fun n => ?_)
  rw [lintegral_indicator_const₀ (hms n)]
  have h1 := ht (n + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : t (n + 1) ^ q = ENNReal.ofReal ((C * Real.exp (d * (n + 2))) ^ q) := by
    simp only [t]
    rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 5; push_cast; ring
  rw [h2]
  simp only [a]
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_right (h1.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))) _
  rw [show 1 + ((n : ℝ) + 1) = 2 + (n : ℝ) by ring]

end CriticalFK.P129
