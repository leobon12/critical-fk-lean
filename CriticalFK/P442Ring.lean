import CriticalFK.P161RingLimit
import CriticalFK.P161Peel
import CriticalFK.S12StatementsBridges

/-! U7.7a, exact and concentration parts: the reference law of the runs. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical Topology
namespace CriticalFK.P442
open S08 P161

lemma half_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

lemma weight_one (m : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ m * 1) = (1 / 2 : ℝ≥0∞) ^ m := by
  rw [mul_one, half_eq, ENNReal.ofReal_pow (by norm_num)]

lemma weight_one_le (m : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ m * 1) ≤ 2 * (1 / 2 : ℝ≥0∞) ^ m := by
  rw [weight_one]
  exact le_mul_of_one_le_left zero_le (by norm_num)

lemma total_one (k : ℕ) : ringTotal (fun _ => 1) k = 1 := by
  rw [← lenSum_one k]
  exact lenSum_congr fun r _ => weight_one _

lemma law_one_apply (k : ℕ) (S : Set (List ℕ)) : ringLaw (fun _ => 1) k S =
    ∑' r, S.indicator (ringMass (fun _ => 1) k) r := by
  rw [ringLaw_apply, total_one, inv_one, one_mul]

lemma law_one_probability (k : ℕ) : IsProbabilityMeasure (ringLaw (fun _ => 1) k) :=
  ⟨by rw [law_one_apply, indicator_univ]; exact total_one k⟩

lemma law_one_lintegral (k : ℕ) (F : List ℕ → ℝ≥0∞) :
    ∫⁻ r, F r ∂ringLaw (fun _ => 1) k = lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * F r) := by
  have h : ringLaw (fun _ => 1) k =
      Measure.sum (fun r => ringMass (fun _ => 1) k r • Measure.dirac r) := by
    ext S hS
    rw [law_one_apply, Measure.sum_apply _ hS]
    refine tsum_congr fun r => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
    by_cases hr : r ∈ S <;> simp [hr]
  rw [h, lintegral_sum_measure]
  refine tsum_congr fun r => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ringMass]
  split_ifs
  · rw [weight_one]
  · rw [zero_mul]

/-- Reference law: exponentially small mass of the bad event, before normalization. -/
lemma bad_mass_one {k : ℕ} (hk : 0 < k) {ε t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 8) :
    (∑' r, {runs : List ℕ | |(runs.sum : ℝ) / k - 1| > ε ∨ RingDiscrepancy runs ε}.indicator
      (ringMass (fun _ => 1) k) r) ≤
      ENNReal.ofReal (4 * (k + 1) * Real.exp ((3 * t ^ 2 - t * ε) * k)) := by
  rw [ringMass_sum]
  set E := ENNReal.ofReal (Real.exp (-(t * (ε * k)))) with hE
  have h1 : lenSum k ({runs : List ℕ | |(runs.sum : ℝ) / k - 1| > ε ∨
      RingDiscrepancy runs ε}.indicator
        fun r => ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + r.sum) * 1)) ≤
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
    refine (weight_one_le _).trans (le_trans ?_ (Finset.single_le_sum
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


/-- Exponential concentration of all partial sums under the reference law. -/
theorem reference_tail (ε : ℝ) (hε : 0 < ε) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    (ringLaw (fun _ => 1) k) {runs | RingDiscrepancy runs ε} ≤
      ENNReal.ofReal (C * Real.exp (-c * k)) := by
  set e := min ε (1 / 2) with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 / 2 := min_le_right _ _
  set δ : ℝ := e ^ 2 / 24 with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨δ, 4 * (1 + 1 / δ), hδ0, by positivity, fun k hk => ?_⟩
  have h1 := bad_mass_one (k := k) hk (ε := e) (t := e / 6) (by positivity) (by linarith)
  rw [← law_one_apply] at h1
  refine (measure_mono ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro r ⟨i, hi, h⟩
    exact Or.inr ⟨i, hi, lt_of_le_of_lt (min_le_left _ _) h⟩
  · have h2 : (3 * (e / 6) ^ 2 - e / 6 * e) * k = δ * k * (-1) + -δ * k := by rw [hδ]; ring
    have hx := Real.add_one_le_exp (δ * k)
    have h3 : (k : ℝ) + 1 ≤ (1 + 1 / δ) * Real.exp (δ * k) := by
      have h4 : (k : ℝ) + 1 ≤ (1 + 1 / δ) * (δ * k + 1) := by
        have : (1 + 1 / δ) * (δ * k + 1) = δ * k + 1 + k + 1 / δ := by field_simp; ring
        have h5 : 0 ≤ δ * k := by positivity
        have h6 : 0 < 1 / δ := by positivity
        linarith
      exact h4.trans (mul_le_mul_of_nonneg_left hx (by positivity))
    rw [h2, Real.exp_add]
    have h7 : Real.exp (δ * k) * Real.exp (δ * k * (-1)) = 1 := by rw [← Real.exp_add]; simp
    calc 4 * ((k : ℝ) + 1) * (Real.exp (δ * k * (-1)) * Real.exp (-δ * k))
        ≤ 4 * ((1 + 1 / δ) * Real.exp (δ * k)) * (Real.exp (δ * k * (-1)) * Real.exp (-δ * k)) := by
          gcongr
      _ = 4 * (1 + 1 / δ) * (Real.exp (δ * k) * Real.exp (δ * k * (-1))) * Real.exp (-δ * k) := by ring
      _ = _ := by rw [h7, mul_one]

/-- U7.7a, concentration part. -/
theorem U7_7a_tilt_of (h1 : CriticalFK.S03.E3_3) : CriticalFK.S12.U7_7a_tilt := by
  refine ⟨reference_tail, fun ε δ a A hε hδ ha _ => ?_⟩
  have h := (ring_runs_tendsto h1 ε hε).eventually_lt_const
    (show (0 : ℝ≥0∞) < ENNReal.ofReal δ from ENNReal.ofReal_pos.2 hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨N / a, fun P hP hP1 k hk => ?_⟩
  refine (measure_mono fun r hr => Or.inr hr).trans_lt (hN k ?_)
  have h2 := (le_div_iff₀ (by linarith : (0 : ℝ) < P)).1 hk.1
  have h3 := (div_le_iff₀ ha).1 hP
  exact_mod_cast (by nlinarith : (N : ℝ) ≤ k)

end CriticalFK.P442
