import CriticalFK.P161Lists
import CriticalFK.P161Decay

/-! The tilted ring law: exact inner perimeter law and concentration of all partial sums. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical Topology
namespace CriticalFK.P161
open S08

def ringTotal (f : ℕ → ℝ) (k : ℕ) : ℝ≥0∞ := ∑' r, ringMass f k r

lemma ringLaw_apply (f : ℕ → ℝ) (k : ℕ) (S : Set (List ℕ)) :
    ringLaw f k S = (ringTotal f k)⁻¹ * ∑' r, S.indicator (ringMass f k) r := by
  have h : ∀ S : Set (List ℕ),
      (Measure.sum (fun runs => ringMass f k runs • Measure.dirac runs)) S =
        ∑' r, S.indicator (ringMass f k) r := by
    intro S
    rw [Measure.sum_apply _ (MeasurableSet.of_discrete)]
    refine tsum_congr fun r => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSet.of_discrete), smul_eq_mul]
    by_cases hr : r ∈ S <;> simp [hr]
  simp only [ringLaw, Measure.smul_apply, smul_eq_mul, h, indicator_univ, ringTotal]

lemma ringMass_sum (f : ℕ → ℝ) (k : ℕ) (S : Set (List ℕ)) :
    (∑' r, S.indicator (ringMass f k) r) =
      lenSum k (S.indicator fun r => ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + r.sum) * f r.sum)) := by
  refine tsum_congr fun r => ?_
  by_cases h : r ∈ S
  · rw [indicator_of_mem h, indicator_of_mem h, ringMass]
  · rw [indicator_of_notMem h, indicator_of_notMem h, ite_self]

lemma choose_term (f : ℕ → ℝ) (k l : ℕ) :
    ENNReal.ofReal ((Nat.choose (k + l - 1) l : ℝ) * (1 / 2 : ℝ) ^ (k + l) * f l) =
      (Nat.choose (k + l - 1) l : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + l) * f l) := by
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

lemma ringTotal_eq (f : ℕ → ℝ) (k : ℕ) : ringTotal f k =
    ∑' j : ℕ, ENNReal.ofReal ((Nat.choose (k + j - 1) j : ℝ) * (1 / 2 : ℝ) ^ (k + j) * f j) := by
  simp_rw [choose_term]
  rw [← lenSum_sum k (fun s => ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + s) * f s))]
  rfl

lemma ringLaw_sum (f : ℕ → ℝ) (k l : ℕ) : ringLaw f k {runs | runs.sum = l} =
    ENNReal.ofReal ((Nat.choose (k + l - 1) l : ℝ) * (1 / 2 : ℝ) ^ (k + l) * f l) /
      (∑' j : ℕ, ENNReal.ofReal ((Nat.choose (k + j - 1) j : ℝ) *
        (1 / 2 : ℝ) ^ (k + j) * f j)) := by
  rw [ringLaw_apply, ← ringTotal_eq, ringMass_sum, ENNReal.div_eq_inv_mul]
  congr 1
  have h := lenSum_sum k
    (fun s => if s = l then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + s) * f s) else 0)
  refine (lenSum_congr fun r _ => ?_).trans (h.trans ?_)
  · by_cases hl : r.sum = l
    · rw [indicator_of_mem (show r ∈ {runs : List ℕ | runs.sum = l} from hl), ite_eq_left hl]
    · rw [indicator_of_notMem (show r ∉ {runs : List ℕ | runs.sum = l} from hl), ite_eq_right hl]
  rw [tsum_eq_single l]
  · rw [choose_term]; simp
  · intro j hj; simp [hj]

lemma half_pow_mul (hr : S03.E3_3) (m l : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ m * S03.f l) = (1 / 2 : ℝ≥0∞) ^ m * ENNReal.ofReal (S03.f l) := by
  have := f_pos hr l
  have hh : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [ENNReal.ofReal_mul (by positivity), hh, ENNReal.ofReal_pow (by norm_num)]

lemma lenSum_one (k : ℕ) : lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum)) = 1 := by
  simpa using lenSum_mgf 1 k 0 (Nat.zero_le _)

lemma weight_le (hr : S03.E3_3) (m l : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ m * S03.f l) ≤ 2 * (1 / 2 : ℝ≥0∞) ^ m := by
  rw [half_pow_mul hr, mul_comm]
  gcongr
  exact (ENNReal.ofReal_le_ofReal (P75.actual_f_le_two hr l)).trans (by simp)

/-- Subexponential lower bound of the normalizer. -/
lemma ringTotal_lower {f : ℕ → ℝ} {c r : ℝ} (hc : 0 < c) (h0 : 0 < r) (h1 : r < 1)
    (hf : ∀ n, c * r ^ n ≤ f n) (k : ℕ) :
    ENNReal.ofReal (c * (1 / (2 - r)) ^ k) ≤ ringTotal f k := by
  have hpos : 0 < 2 - r := by linarith
  have h := lenSum_mgf (ENNReal.ofReal r) k k le_rfl
  rw [geoM_ofReal h0.le (by linarith)] at h
  rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow (by positivity), ← h, ← lenSum_mul_left]
  refine lenSum_mono fun r' hr' => ?_
  rw [← hr', List.take_length]
  have hh : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [hh, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow h0.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc.le]
  apply ENNReal.ofReal_le_ofReal
  calc _ = (1 / 2 : ℝ) ^ (r'.length + r'.sum) * (c * r ^ r'.sum) := by ring
    _ ≤ _ := by gcongr; exact hf _

lemma ringTotal_ne_zero (hr : S03.E3_3) (k : ℕ) : ringTotal S03.f k ≠ 0 := by
  obtain ⟨c, hc, h⟩ := f_lower hr (r := 1 / 2) (by norm_num) (by norm_num)
  refine (lt_of_lt_of_le ?_ (ringTotal_lower hc (by norm_num) (by norm_num) h k)).ne'
  apply ENNReal.ofReal_pos.mpr; positivity

lemma ringTotal_ne_top (hr : S03.E3_3) (k : ℕ) : ringTotal S03.f k ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := 2) (by norm_num) ?_
  calc ringTotal S03.f k ≤ lenSum k (fun r => 2 * (1 / 2 : ℝ≥0∞) ^ (k + r.sum)) :=
        lenSum_mono fun r _ => weight_le hr _ _
    _ = 2 := by rw [lenSum_mul_left, lenSum_one, mul_one]

lemma ringLaw_probability (hr : S03.E3_3) (k : ℕ) : IsProbabilityMeasure (ringLaw S03.f k) := by
  refine ⟨?_⟩
  rw [ringLaw_apply]
  rw [indicator_univ]
  exact ENNReal.inv_mul_cancel (ringTotal_ne_zero hr k) (ringTotal_ne_top hr k)

end CriticalFK.P161
