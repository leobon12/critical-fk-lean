import CriticalFK.P163LengthMatching
import CriticalFK.P163MarkLocalization

/-! The two slot correction vanishes in the Cauchy scaling. For positive
jumps the ratio of the two ring boundaries supplies the child size. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

def stepRuns : Step → List ℕ
  | .bridge _ _ => []
  | .face _ r => r

lemma positive_step {s : Step} (hs : 0 < (s.increment : ℝ)) :
    ∃ c r, s = .face c r ∧ 0 < r.length := by
  cases s with
  | bridge c j => simp only [Step.increment, Int.cast_sub, Int.cast_neg, Int.cast_natCast,
      Int.cast_ofNat] at hs; linarith [Nat.cast_nonneg (α := ℝ) j]
  | face c r =>
    refine ⟨c, r, rfl, ?_⟩
    simp only [Step.increment, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at hs
    exact_mod_cast (show (0 : ℝ) < r.length by linarith)

lemma negative_marks {P : ℕ → ℝ} (hP : ∀ n, 0 < P n) (ht : Tendsto P atTop atTop)
    {s : ℕ → Step} {J : ℝ} (hJ : J < 0)
    (hc : Tendsto (fun n => ((s n).increment : ℝ) / P n) atTop (𝓝 J)) :
    Tendsto (fun n => ((s n).child : ℝ) / P n) atTop (𝓝 |J|) ∧
      ∀ᶠ n in atTop, ∃ c j, s n = .bridge c j := by
  have htwo : Tendsto (fun n => (2 : ℝ) / P n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hh := hc.add htwo
  rw [add_zero] at hh
  have hb : ∀ᶠ n in atTop, ∃ c j, s n = .bridge c j := by
    filter_upwards [hh.eventually_lt_const hJ] with n hn
    cases he : s n with
    | bridge c j => exact ⟨c, j, rfl⟩
    | face c r =>
      simp only [he, Step.increment, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at hn
      have hr : 0 ≤ (r.length : ℝ) / P n := div_nonneg (Nat.cast_nonneg _) (hP n).le
      have hx : ((r.length : ℝ) - 2) / P n + 2 / P n = r.length / P n := by ring
      linarith
  refine ⟨?_, hb⟩
  have H := hc.neg.sub htwo
  rw [sub_zero, ← abs_of_neg hJ] at H
  apply H.congr'
  filter_upwards [hb] with n ⟨c, j, hj⟩
  simp only [hj, Step.increment, Step.child, Int.cast_sub, Int.cast_neg,
    Int.cast_natCast, Int.cast_ofNat]
  ring

theorem positive_marks {P : ℕ → ℝ} (hP : ∀ n, 0 < P n) (ht : Tendsto P atTop atTop)
    {s : ℕ → Step} {J : ℝ} (hJ : 0 < J)
    (hc : Tendsto (fun n => ((s n).increment : ℝ) / P n) atTop (𝓝 J))
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ c r, s n = .face c r →
      ¬ ringBad ε r.length r) :
    Tendsto (fun n => ((s n).child : ℝ) / P n) atTop (𝓝 |J|) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        match s n with | .bridge _ _ => True | .face _ r => ¬ RingDiscrepancy r ε := by
  have hp : ∀ᶠ n in atTop, 0 < ((s n).increment : ℝ) := by
    filter_upwards [hc.eventually_const_lt hJ] with n hn
    exact (div_pos_iff_of_pos_right (hP n)).mp hn
  have hf : ∀ᶠ n in atTop, ∃ c r, s n = .face c r ∧ 0 < r.length :=
    hp.mono fun n hn => positive_step hn
  let r : ℕ → List ℕ := fun n => stepRuns (s n)
  have hratio : Tendsto (fun n => ((r n).sum : ℝ) / (r n).length) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hf, hg (ε / 2) (half_pos hε)] with n ⟨c, r', he, hlen⟩ hn
    have hh := hn c r' he
    have hle : |(r'.sum : ℝ) / r'.length - 1| ≤ ε / 2 := le_of_not_gt fun H => hh (Or.inl H)
    simpa only [r, he, stepRuns, Real.dist_eq] using hle.trans_lt (half_lt_self hε)
  have htwo : Tendsto (fun n => (2 : ℝ) / P n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hlen : Tendsto (fun n => ((r n).length : ℝ) / P n) atTop (𝓝 J) := by
    have H := hc.add htwo
    rw [add_zero] at H
    apply H.congr'
    filter_upwards [hf] with n ⟨c, r', he, hlen⟩
    simp only [r, he, stepRuns, Step.increment, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    ring
  refine ⟨?_, fun ε hε => ?_⟩
  · have H := hratio.mul hlen
    rw [one_mul, ← abs_of_pos hJ] at H
    apply H.congr'
    filter_upwards [hf] with n ⟨c, r', he, hlen⟩
    have hn : (r'.length : ℝ) ≠ 0 := by exact_mod_cast hlen.ne'
    simp only [r, he, stepRuns, Step.child]
    field_simp
  · filter_upwards [hg ε hε] with n hn
    cases he : s n with
    | bridge c j => trivial
    | face c r => exact fun hh => hn c r he (Or.inr hh)

#print axioms positive_marks
#print axioms negative_marks
end CriticalFK.P163
