import CriticalFK.P161RingLaw

/-! Exponential concentration of all partial sums of the runs before normalization. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical Topology
namespace CriticalFK.P161
open S08

lemma exp_quad {t : ℝ} (h1 : -(1 / 8) ≤ t) (h2 : t ≤ 1 / 8) :
    Real.exp (-(t + 3 * t ^ 2)) ≤ 2 - Real.exp t := by
  have a := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := t)
    (abs_le.mpr ⟨by linarith, by linarith⟩))).2
  have b := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -(t + 3 * t ^ 2))
    (abs_le.mpr ⟨by nlinarith, by nlinarith⟩))).2
  have ht : t ^ 2 ≤ 1 / 64 := by nlinarith
  have h3 : |t| ≤ 1 / 8 := abs_le.mpr ⟨h1, h2⟩
  have h4 : t * t ^ 2 ≤ 1 / 8 * t ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht)]

/-- Exponential moment of a centred partial sum, before the tilt. -/
lemma partial_mgf {t : ℝ} (h1 : -(1 / 8) ≤ t) (h2 : t ≤ 1 / 8) (k i : ℕ) (hi : i ≤ k) :
    lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
      ENNReal.ofReal (Real.exp (t * (((r.take i).sum : ℝ) - i)))) ≤
      ENNReal.ofReal (Real.exp (3 * t ^ 2 * k)) := by
  have hq := exp_quad h1 h2
  have hpos : 0 < 2 - Real.exp t := (Real.exp_pos _).trans_le hq
  have e : ∀ r : List ℕ, (1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
      ENNReal.ofReal (Real.exp (t * (((r.take i).sum : ℝ) - i))) =
      ENNReal.ofReal (Real.exp (-(t * i))) * ((1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
        ENNReal.ofReal (Real.exp t) ^ (r.take i).sum) := by
    intro r
    have : Real.exp (t * (((r.take i).sum : ℝ) - i)) =
        Real.exp (-(t * i)) * Real.exp t ^ (r.take i).sum := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [this, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (Real.exp_pos _).le]
    ring
  simp_rw [e]
  rw [lenSum_mul_left, lenSum_mgf _ _ _ hi, geoM_ofReal (Real.exp_pos _).le (by linarith),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have h3 : 1 / (2 - Real.exp t) ≤ Real.exp (t + 3 * t ^ 2) := by
    rw [div_le_iff₀ hpos]
    calc (1 : ℝ) = Real.exp (t + 3 * t ^ 2) * Real.exp (-(t + 3 * t ^ 2)) := by
          rw [← Real.exp_add]; simp
      _ ≤ _ := by gcongr
  calc _ ≤ Real.exp (-(t * i)) * Real.exp (t + 3 * t ^ 2) ^ i := by gcongr
    _ = Real.exp (3 * t ^ 2 * i) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have : (i : ℝ) ≤ k := by exact_mod_cast hi
        gcongr

/-- A bad run vector has one partial sum away from its mean. -/
lemma bad_index {k : ℕ} (hk : 0 < k) {ε : ℝ} {r : List ℕ} (hlen : r.length = k)
    (h : |(r.sum : ℝ) / k - 1| > ε ∨ RingDiscrepancy r ε) :
    ∃ i ∈ Finset.range (k + 1), ε * k < |((r.take i).sum : ℝ) - i| := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have key : ∀ s i : ℝ, ε < |s / k - i / k| → ε * k < |s - i| := by
    intro s i h
    rw [← sub_div, abs_div, abs_of_pos hk0, lt_div_iff₀ hk0] at h
    exact h
  rcases h with h | ⟨i, hi, h⟩
  · refine ⟨k, by simp, key _ _ ?_⟩
    rw [← hlen, List.take_length, hlen, div_self hk0.ne']
    exact h
  · rw [hlen] at hi h
    exact ⟨i, Finset.mem_range.mpr (by omega), key _ _ h⟩

lemma exp_two_sided {t a x : ℝ} (ht : 0 ≤ t) (h : a < |x|) :
    1 ≤ Real.exp (-(t * a)) * (Real.exp (t * x) + Real.exp (-t * x)) := by
  rcases lt_abs.mp h with h | h
  · have : 1 ≤ Real.exp (-(t * a)) * Real.exp (t * x) := by
      rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
    have h2 := mul_pos (Real.exp_pos (-(t * a))) (Real.exp_pos (-t * x))
    rw [mul_add]; linarith
  · have : 1 ≤ Real.exp (-(t * a)) * Real.exp (-t * x) := by
      rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
    have h2 := mul_pos (Real.exp_pos (-(t * a))) (Real.exp_pos (t * x))
    rw [mul_add]; linarith

/-- Numerator: exponentially small mass of the bad event, before normalization. -/
lemma bad_mass (hr : S03.E3_3) {k : ℕ} (hk : 0 < k) {ε t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 8) :
    (∑' r, {runs : List ℕ | |(runs.sum : ℝ) / k - 1| > ε ∨ RingDiscrepancy runs ε}.indicator
      (ringMass S03.f k) r) ≤
      ENNReal.ofReal (4 * (k + 1) * Real.exp ((3 * t ^ 2 - t * ε) * k)) := by
  rw [ringMass_sum]
  set E := ENNReal.ofReal (Real.exp (-(t * (ε * k)))) with hE
  have h1 : lenSum k ({runs : List ℕ | |(runs.sum : ℝ) / k - 1| > ε ∨
      RingDiscrepancy runs ε}.indicator
        fun r => ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + r.sum) * S03.f r.sum)) ≤
      lenSum k (fun r => ∑ i ∈ Finset.range (k + 1), (2 * E) *
        ((1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
          ENNReal.ofReal (Real.exp (t * (((r.take i).sum : ℝ) - i))) +
        (1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
          ENNReal.ofReal (Real.exp (-t * (((r.take i).sum : ℝ) - i))))) := by
    refine lenSum_mono fun r hlen => ?_
    by_cases hb : r ∈ {runs : List ℕ | |(runs.sum : ℝ) / k - 1| > ε ∨ RingDiscrepancy runs ε}
    swap
    · rw [indicator_of_notMem hb]; exact zero_le
    rw [indicator_of_mem hb]
    obtain ⟨i, hi, hx⟩ := bad_index hk hlen hb
    refine (weight_le hr _ _).trans (le_trans ?_ (Finset.single_le_sum
      (f := fun i => (2 * E) * ((1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
          ENNReal.ofReal (Real.exp (t * (((r.take i).sum : ℝ) - i))) +
        (1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
          ENNReal.ofReal (Real.exp (-t * (((r.take i).sum : ℝ) - i)))))
      (fun _ _ => zero_le) hi))
    have h2 := ENNReal.ofReal_le_ofReal (exp_two_sided ht0 hx)
    rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← hE] at h2
    calc _ = 2 * (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * 1 := (mul_one _).symm
      _ ≤ 2 * (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * _ := mul_le_mul_right h2 _
      _ = _ := by ring
  refine h1.trans ?_
  have h2 : ∀ G : ℕ → List ℕ → ℝ≥0∞, lenSum k (fun r => ∑ i ∈ Finset.range (k + 1), G i r) =
      ∑ i ∈ Finset.range (k + 1), lenSum k (G i) := by
    intro G
    simp only [lenSum]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact tsum_congr fun r => by split_ifs <;> simp
  have h3 : ∀ G H : List ℕ → ℝ≥0∞, lenSum k (fun r => G r + H r) = lenSum k G + lenSum k H := by
    intro G H
    simp only [lenSum]
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun r => by split_ifs <;> simp
  rw [h2]
  have h4 : ∀ i ∈ Finset.range (k + 1), lenSum k (fun r => (2 * E) *
        ((1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
          ENNReal.ofReal (Real.exp (t * (((r.take i).sum : ℝ) - i))) +
        (1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
          ENNReal.ofReal (Real.exp (-t * (((r.take i).sum : ℝ) - i))))) ≤
      ENNReal.ofReal (4 * Real.exp ((3 * t ^ 2 - t * ε) * k)) := by
    intro i hi
    have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
    rw [lenSum_mul_left, h3]
    have a := partial_mgf (t := t) (by linarith) ht k i hi'
    have b := partial_mgf (t := -t) (by linarith) (by linarith) k i hi'
    rw [neg_sq] at b
    refine (mul_le_mul_right (add_le_add a b) _).trans (le_of_eq ?_)
    rw [hE, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : Real.exp ((3 * t ^ 2 - t * ε) * k) =
        Real.exp (-(t * (ε * k))) * Real.exp (3 * t ^ 2 * k) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  refine (Finset.sum_le_card_nsmul _ _ _ h4).trans (le_of_eq ?_)
  rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; push_cast; ring

end CriticalFK.P161
