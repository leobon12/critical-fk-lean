import CriticalFK.P580Repair
import CriticalFK.P398

/-! P580: the comparison of the good-time budget with `B(P)` for the true exponent, and the size of
the units on the shorter range (p. 180). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P580
open I01

theorem scale_pos (P : ℝ) : 0 < S18.scale A P := S18.A_pos _ _ _

theorem ratioBound (hg : I01.E9_13_actual) {c : S20.ScaleParameters} (hc : c.Valid)
    (hx : CriticalExponent c.xi) : S20.PowerRatioBound (S18.scale A) c.exponents.sigma := by
  obtain ⟨h0, D, hD⟩ := hx
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hc.1
  obtain ⟨K, hK, h⟩ := (hg ⟨c.xi, h0⟩ D hD).1 c.exponents.sigma (by linarith)
    (h5.trans_le (min_le_left _ _))
  exact ⟨fun x _ => scale_pos x, K, 1, hK, le_rfl, fun x y hx hxy => h x y hx hxy⟩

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

theorem goodBudget_pos (c : S20.ScaleParameters) (s : S20.LargeParameters) :
    0 < S20.goodBudget c (S18.scale A) s := mul_pos (scale_pos _) (Real.exp_pos _)

/-- p.180: every fixed multiple of `B(P)` is below the budget, uniformly on the shorter range. -/
theorem budget (hg : I01.E9_13_actual) {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence c s) (hx : CriticalExponent c.xi) (K : ℝ) :
    ∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n),
      K * S18.scale A (levelPerimeter c (s n) i) ≤ S20.goodBudget c (S18.scale A) (s n) := by
  filter_upwards [(P398.U10_3_scales_of c s hs).2.2 _ (ratioBound hg hs.1 hx) K 1 one_pos]
    with n hn i hi
  have h := (abs_lt.1 (hn _ (level_interval hs.1 hi))).2
  exact ((div_lt_one (goodBudget_pos _ _)).1 h).le

/-- All time units of the shorter range tend to infinity together. -/
theorem levelTime_large {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence c s) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n), M ≤ levelTime c (s n) i := by
  obtain ⟨ε, l, u, hε, -, -, h⟩ := (P398.U10_3_scales_of c s hs).1 0
  filter_upwards [h, ((tendsto_rpow_atTop hε).comp hs.2.1).eventually_ge_atTop M] with n hn hM i hi
  exact hM.trans (hn _ (interval_sub hs.1 _ (level_interval hs.1 hi))).1

theorem T_nonneg (s : S20.LargeParameters) : 0 ≤ s.T := Nat.cast_nonneg _

/-- A fixed multiple of the time unit is below the window `T exp(-aN)` of good times. -/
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

end CriticalFK.P580
