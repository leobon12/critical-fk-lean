import CriticalFK.P75DiskIdentification
import CriticalFK.F10DiskMass

/-! Critical perimeter weights as a fixed point of the disk recursion. The second
moment is infinite, hence no exponential decay. Only E3.3 is used. -/
noncomputable section
open scoped NNReal ENNReal BigOperators
namespace CriticalFK.P161
open F10

/-- Second moment of the number of lives left to the first player of a fair race. -/
def raceSq (q l : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (q + 1), (nbKernel k l : ℝ) * ((q : ℝ) + 1 - k) ^ 2

lemma nbKernel_pascal_real (k l : ℕ) : (nbKernel (k + 1) (l + 1) : ℝ) =
    (1 / 2) * (nbKernel k (l + 1) + nbKernel (k + 1) l) := by
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (nbKernel_pascal k l)
  simpa using this

lemma nbKernel_zero_real (l : ℕ) : (nbKernel 0 l : ℝ) = (1 / 2) ^ (l + 1) := by
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (nbKernel_zero l)
  simpa using this

lemma nbKernel_right_zero_real (l : ℕ) : (nbKernel l 0 : ℝ) = (1 / 2) ^ (l + 1) := by
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (nbKernel_right_zero l)
  simpa using this

lemma raceSq_zero (l : ℕ) : raceSq 0 l = (1 / 2) ^ (l + 1) := by
  simp [raceSq, nbKernel_zero_real]

lemma raceSq_succ (q l : ℕ) :
    raceSq (q + 1) (l + 1) = (1 / 2) * (raceSq q (l + 1) + raceSq (q + 1) l) := by
  unfold raceSq
  rw [Finset.sum_range_succ' _ (q + 1), Finset.sum_range_succ' (fun k =>
    (nbKernel k l : ℝ) * (((q + 1 : ℕ) : ℝ) + 1 - k) ^ 2) (q + 1)]
  simp_rw [nbKernel_pascal_real, nbKernel_zero_real]
  rw [← add_assoc, ← Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  · push_cast; ring

lemma raceSq_right_zero (q : ℕ) :
    raceSq (q + 1) 0 = (1 / 2) * (((q : ℝ) + 2) ^ 2 + raceSq q 0) := by
  unfold raceSq
  rw [Finset.sum_range_succ' _ (q + 1), mul_add, Finset.mul_sum, add_comm]
  congr 1
  · simp [nbKernel_right_zero_real]; ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [nbKernel_right_zero_real]
    push_cast; ring

lemma race_boundary (q : ℕ) : 1 + (q : ℝ) ^ 2 ≤ raceSq q 0 + raceSq 0 q := by
  induction q with
  | zero => norm_num [raceSq_zero]
  | succ q ih =>
    rw [raceSq_right_zero, raceSq_zero]
    rw [raceSq_zero] at ih
    have : (1 / 2 : ℝ) ^ (q + 1 + 1) = (1 / 2) * (1 / 2) ^ (q + 1) := by ring
    rw [this]; push_cast; nlinarith

/-- The race lasts at least one step: variance at least one. -/
lemma race_lower (q l : ℕ) : 1 + ((q : ℝ) - l) ^ 2 ≤ raceSq q l + raceSq l q := by
  induction q generalizing l with
  | zero => have := race_boundary l; simp only [Nat.cast_zero, zero_sub, neg_sq]; linarith
  | succ q ihq =>
    induction l with
    | zero => have := race_boundary (q + 1); simpa using this
    | succ l ihl =>
      have h1 := ihq (l + 1)
      rw [raceSq_succ, raceSq_succ]
      push_cast at h1 ihl ⊢
      nlinarith

/-- One term of the ring sum, tested with the square of the perimeter. -/
def raceE (q l : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (q + 1), (nbKernel k l : ℝ≥0∞) * ((q + 1 - k : ℕ) : ℝ≥0∞) ^ 2

lemma raceE_eq (q l : ℕ) : raceE q l = ENNReal.ofReal (raceSq q l) := by
  unfold raceE raceSq
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ q + 1 := by have := Finset.mem_range.mp hk; omega
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
  congr 1
  have : ((q : ℝ) + 1 - k) = ((q + 1 - k : ℕ) : ℝ) := by push_cast [Nat.cast_sub hk']; ring
  rw [this, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]

/-- Arithmetic of the two tested terms. -/
lemma race_pair (q l : ℕ) :
    (2 * (q : ℝ≥0∞) ^ 2 + 2 * (l : ℝ≥0∞) ^ 2 + 5) ≤
      ((q + l + 2 : ℕ) : ℝ≥0∞) ^ 2 + (raceE q l + raceE l q) := by
  have h0 : ∀ q l, 0 ≤ raceSq q l := fun q l => by
    unfold raceSq; positivity
  have h := race_lower q l
  rw [raceE_eq, raceE_eq, ← ENNReal.ofReal_add (h0 _ _) (h0 _ _)]
  have e1 : (2 * (q : ℝ≥0∞) ^ 2 + 2 * (l : ℝ≥0∞) ^ 2 + 5) =
      ENNReal.ofReal (2 * (q : ℝ) ^ 2 + 2 * (l : ℝ) ^ 2 + 5) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
    simp
  have e2 : ((q + l + 2 : ℕ) : ℝ≥0∞) ^ 2 = ENNReal.ofReal (((q : ℝ) + l + 2) ^ 2) := by
    rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [e1, e2, ← ENNReal.ofReal_add (by positivity) (add_nonneg (h0 _ _) (h0 _ _))]
  apply ENNReal.ofReal_le_ofReal
  have : 0 ≤ (q : ℝ) := by positivity
  have : 0 ≤ (l : ℝ) := by positivity
  nlinarith

lemma bridge_test (ν : ℕ → ℝ≥0∞) :
    (∑' p : ℕ, ((p + 1 : ℕ) : ℝ≥0∞) ^ 2 * ∑ i ∈ Finset.range p, ν i * ν (p - 1 - i)) =
      ∑' q, ∑' l, ν q * ν l * ((q + l + 2 : ℕ) : ℝ≥0∞) ^ 2 := by
  rw [tsum_eq_zero_add' ENNReal.summable, tsum_triangle]
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, Nat.add_sub_cancel]
  refine tsum_congr fun j => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ j := by simpa [Nat.lt_succ_iff] using hk
  rw [show k + (j - k) + 2 = j + 1 + 1 by omega]; ring

lemma face_test (ν : ℕ → ℝ≥0∞) :
    (∑' p : ℕ, ((p + 1 : ℕ) : ℝ≥0∞) ^ 2 *
      ∑' k, ∑' l, (nbKernel k l : ℝ≥0∞) * ν l * ν (p + k)) =
      ∑' q, ∑' l, ν q * ν l * raceE q l := by
  have h := tsum_shift_triangle (fun k j =>
    ∑' l, ((j - k + 1 : ℕ) : ℝ≥0∞) ^ 2 * ((nbKernel k l : ℝ≥0∞) * ν l * ν j))
  simp only [Nat.add_sub_cancel] at h
  simp_rw [← ENNReal.tsum_mul_left]
  rw [h]
  refine tsum_congr fun q => ?_
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun l => ?_
  rw [raceE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ q := by simpa [Nat.lt_succ_iff] using hk
  rw [show q + 1 - k = q - k + 1 by omega]; ring

/-- A solution of the critical recursion with mass two has no second moment. -/
theorem second_moment_top {ν : ℕ → ℝ≥0∞} (hν : diskStep ν = ν) (hs : ∑' p, ν p = 2) :
    (∑' p : ℕ, (p : ℝ≥0∞) ^ 2 * ν p) = ⊤ := by
  by_contra hB
  set B := ∑' p : ℕ, (p : ℝ≥0∞) ^ 2 * ν p with hBdef
  have hstep : B = (1 / 8) * (∑' q, ∑' l, ν q * ν l * ((q + l + 2 : ℕ) : ℝ≥0∞) ^ 2) +
      (1 / 4) * ∑' q, ∑' l, ν q * ν l * raceE q l := by
    rw [hBdef]
    conv_lhs => rw [← hν]
    rw [tsum_eq_zero_add' ENNReal.summable, ← bridge_test, ← face_test]
    simp only [diskStep, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add,
      Nat.add_one_sub_one]
    simp_rw [show ∀ p k : ℕ, p + 1 + k - 1 = p + k by omega,
      show ∀ p i : ℕ, p + 1 - 2 - i = p - 1 - i by omega, ← coe_nbKernel]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine tsum_congr fun p => ?_
    ring
  have hsym : (1 / 4 : ℝ≥0∞) * (∑' q, ∑' l, ν q * ν l * raceE q l) =
      (1 / 8) * ∑' q, ∑' l, ν q * ν l * (raceE q l + raceE l q) := by
    have e : (∑' q, ∑' l, ν q * ν l * (raceE q l + raceE l q)) =
        2 * ∑' q, ∑' l, ν q * ν l * raceE q l := by
      simp_rw [mul_add, ENNReal.tsum_add]
      rw [two_mul]; congr 1
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun q => tsum_congr fun l => by ring
    rw [e, ← mul_assoc]; congr 1
    simpa using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (show (1 / 4 : ℝ≥0) = 1 / 8 * 2 by norm_num)
  have hlow : (1 / 8 : ℝ≥0∞) * (∑' q, ∑' l, ν q * ν l *
      (2 * (q : ℝ≥0∞) ^ 2 + 2 * (l : ℝ≥0∞) ^ 2 + 5)) ≤ B := by
    rw [hstep, hsym, ← mul_add, ← ENNReal.tsum_add]
    simp_rw [← ENNReal.tsum_add, ← mul_add]
    refine mul_le_mul_right (ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun l => ?_) _
    have h := race_pair q l
    rw [← mul_add 2] at h
    exact mul_le_mul_right h _
  have hval : (∑' q, ∑' l, ν q * ν l * (2 * (q : ℝ≥0∞) ^ 2 + 2 * (l : ℝ≥0∞) ^ 2 + 5)) =
      8 * B + 20 := by
    have e : ∀ q l : ℕ, ν q * ν l * (2 * (q : ℝ≥0∞) ^ 2 + 2 * (l : ℝ≥0∞) ^ 2 + 5) =
        2 * ((q : ℝ≥0∞) ^ 2 * ν q) * ν l + 2 * ν q * ((l : ℝ≥0∞) ^ 2 * ν l) + 5 * ν q * ν l := by
      intro q l; ring
    simp_rw [e, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      ENNReal.tsum_mul_left, hs, ← hBdef]
    ring
  rw [hval] at hlow
  have hr := ENNReal.toReal_mono hB hlow
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul] at hr
  norm_num at hr
  linarith

/-- The normalized critical weights, extended nonnegative version. -/
def nu (p : ℕ) : ℝ≥0∞ := ENNReal.ofReal (S03.f p)

lemma f_pos (hr : S03.E3_3) (p : ℕ) : 0 < S03.f p :=
  (P75.critical_finite_positive_of_recursion hr p).2.2

lemma nu_eq (hr : S03.E3_3) : nu = P75.normalizedPartition := by
  funext p
  rw [nu, S03.f, ENNReal.ofReal_mul (zpow_nonneg P75.cStar_pos.le _), S03.F,
    ENNReal.ofReal_toReal (P75.critical_finite_positive_of_recursion hr p).2.1,
    P75.normalizedPartition_eq]

lemma nu_fixed (hr : S03.E3_3) : diskStep nu = nu := by
  rw [nu_eq hr]; exact P75.normalizedPartition_fixed hr

lemma nu_sum (hr : S03.E3_3) : ∑' p, nu p = 2 := by
  rw [nu_eq hr]; exact P75.normalizedPartition_sum hr

lemma f_super (hr : S03.E3_3) (a b : ℕ) :
    S03.f a / 8 * (S03.f b / 8) ≤ S03.f (a + b + 2) / 8 := by
  have h : (1 / 8 : ℝ≥0∞) * (nu a * nu b) ≤ nu (a + b + 2) := by
    conv_rhs => rw [← nu_fixed hr]
    rw [diskStep, ite_eq_right (by omega)]
    refine le_trans ?_ (le_add_right le_rfl)
    gcongr
    have := Finset.single_le_sum (f := fun i => nu i * nu (a + b + 2 - 2 - i))
      (fun _ _ => zero_le) (show a ∈ Finset.range (a + b + 2 - 1) from Finset.mem_range.mpr (by omega))
    simpa [show a + b + 2 - 2 - a = b by omega] using this
  have hr' := ENNReal.toReal_mono (by simp [nu]) h
  simp only [ENNReal.toReal_mul, nu, ENNReal.toReal_ofReal (f_pos hr _).le] at hr'
  norm_num at hr'
  linarith

end CriticalFK.P161
