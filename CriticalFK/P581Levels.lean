import CriticalFK.P398
import CriticalFK.P574Typical
import CriticalFK.P511Levels

/-! P581: the size of the units on the shorter range of levels (p. 180), and typical probabilities as
averages over the levels. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P581
open I01

variable {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}

theorem level_interval {c : S20.ScaleParameters} (hc : c.Valid) {s : S20.LargeParameters} {i : ℤ}
    (hi : i ∈ S20.logLevels c s) : Real.log c.shellRatio * i ∈ S20.scaleInterval c s := by
  have hR : (2:ℝ) ≤ c.shellRatio := by exact_mod_cast hc.2.2.2.2.2.2.2
  have hlog : 0 < Real.log c.shellRatio := Real.log_pos (by linarith)
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  have h1 := (div_le_iff₀ hlog).1 (Int.ceil_le.1 h1)
  have h2 := (le_div_iff₀ hlog).1 (Int.le_floor.1 h2)
  exact ⟨by linarith, by linarith⟩

theorem interval_sub {c : S20.ScaleParameters} (hc : c.Valid) (s : S20.LargeParameters) {y : ℝ}
    (hy : y ∈ S20.scaleInterval c s) : y ∈ Icc (0:ℝ) (c.exponents.b * s.N + 0) := by
  have ha : 1 < c.exponents.a := hc.1.2.2.2.2.2.2.2.1
  have hN : (0:ℝ) ≤ s.N := Nat.cast_nonneg _
  have h3 : 0 ≤ c.aPlus * s.N := mul_nonneg (by linarith [hc.2.1]) hN
  have h4 : c.bMinus * s.N ≤ c.exponents.b * s.N := mul_le_mul_of_nonneg_right hc.2.2.2.1.le hN
  exact ⟨h3.trans hy.1, by linarith [hy.2]⟩

theorem levelTime_large {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence c s) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n), M ≤ levelTime c (s n) i := by
  obtain ⟨ε, l, u, hε, -, -, h⟩ := (P398.U10_3_scales_of c s hs).1 0
  filter_upwards [h, ((tendsto_rpow_atTop hε).comp hs.2.1).eventually_ge_atTop M] with n hn hM i hi
  exact hM.trans (hn _ (interval_sub hs.1 _ (level_interval hs.1 hi))).1

theorem T_nonneg (s : S20.LargeParameters) : 0 ≤ s.T := Nat.cast_nonneg _

theorem time_small {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence c s) (K : ℝ) :
    ∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n),
      K * levelTime c (s n) i ≤ S19.timeWidth (s n).T (c.exponents.a * (s n).N) := by
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  have hd : 0 < c.aPlus - c.exponents.a := by linarith [hs.1.2.1]
  have h1 : Tendsto (fun n => |K| * Real.exp (-((c.aPlus - c.exponents.a) * (s n).N))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hN.const_mul_atTop hd)).const_mul |K|
  filter_upwards [h1.eventually_le_const one_pos] with n hn i hi
  have hy := (level_interval hs.1 hi).1
  have h2 : levelTime c (s n) i ≤ (s n).T * Real.exp (-(c.aPlus * (s n).N)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (T_nonneg _)
  have h0 : 0 ≤ levelTime c (s n) i := mul_nonneg (T_nonneg _) (Real.exp_pos _).le
  have h3 : Real.exp (-(c.aPlus * (s n).N)) =
      Real.exp (-((c.aPlus - c.exponents.a) * (s n).N)) * Real.exp (-(c.exponents.a * (s n).N)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc K * levelTime c (s n) i ≤ |K| * levelTime c (s n) i :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ |K| * ((s n).T * Real.exp (-(c.aPlus * (s n).N))) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = (|K| * Real.exp (-((c.aPlus - c.exponents.a) * (s n).N))) *
        ((s n).T * Real.exp (-(c.exponents.a * (s n).N))) := by rw [h3]; ring
    _ ≤ 1 * ((s n).T * Real.exp (-(c.exponents.a * (s n).N))) :=
        mul_le_mul_of_nonneg_right hn (mul_nonneg (T_nonneg _) (Real.exp_pos _).le)
    _ = _ := by rw [one_mul]; rfl

theorem exp_small (hs : S20.AdmissibleSequence c s) {d : ℝ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Real.exp (-(d * (s n).N)) < ε := by
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hN.const_mul_atTop hd)).eventually_lt_const hε

theorem perimeter_bounds (hs : S20.AdmissibleSequence c s) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n),
      K ≤ levelPerimeter c (s n) i ∧ K * levelPerimeter c (s n) i ≤ (s n).p := by
  have hd : 0 < c.aPlus := by linarith [hs.1.2.1, hs.1.1.2.2.2.2.2.2.2.1]
  have hpi := P398.pi_sq_bounds
  filter_upwards [levelTime_large hs 1, P398.logs_large hs 0 (5*K), P398.units hs 0,
    exp_small hs hd (show 0 < 1/(2*K) by positivity)] with n h1 h2 h3 h4 i hi
  obtain ⟨hy1,hy2⟩ := level_interval hs.1 hi
  have hy := interval_sub hs.1 (s n) (level_interval hs.1 hi)
  constructor
  · obtain ⟨-,h5⟩ := h2 _ hy
    have h6 := h1 i hi
    change K ≤ 2 / Real.pi ^ 2 * levelTime c (s n) i * Real.log (levelTime c (s n) i)
    change 5*K ≤ Real.log (levelTime c (s n) i) at h5
    have h7 : (1:ℝ)/5 ≤ 2 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    calc K = 1/5 * 1 * (5*K) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul h7 h6 zero_le_one (by linarith)) h5 (by positivity)
        (mul_nonneg (by linarith) (by linarith))
  · obtain ⟨-,-,-,-,-,h5⟩ := h3 _ hy.1 hy.2
    have h6 : Real.exp (-(Real.log c.shellRatio * i)) ≤ 1/(2*K) :=
      (Real.exp_le_exp.2 (by linarith)).trans h4.le
    have hp : (0:ℝ) ≤ (s n).p := Nat.cast_nonneg _
    calc K * levelPerimeter c (s n) i
        ≤ K * (2 * (s n).p * Real.exp (-(Real.log c.shellRatio * i))) :=
          mul_le_mul_of_nonneg_left h5 hK.le
      _ ≤ K * (2 * (s n).p * (1/(2*K))) := by gcongr
      _ = _ := by field_simp

theorem typical_level {buffers : S19.Buffers} {interval : ℕ → ℕ} (h : ∀ᶠ n in atTop, IsProbabilityMeasure
      (S20.liftedLaw c (helperExperiment c buffers s interval) n)) :
    ∀ᶠ n in atTop, ∀ A : Set ((HelperSample × (Fin c.moment → ℤ)) × ℤ),
      S20.typicalLaw c (helperExperiment c buffers s interval) n A =
        ((S20.logLevels c (s n)).card : ℝ≥0∞)⁻¹ * ∑ i ∈ S20.logLevels c (s n),
          S20.liftedLaw c (helperExperiment c buffers s interval) n {x | (x,i) ∈ A} := by
  filter_upwards [h] with n h A
  exact P574.typical_apply (helperExperiment c buffers s interval) n (A := A) .of_discrete

end CriticalFK.P581
