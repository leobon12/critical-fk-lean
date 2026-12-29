import CriticalFK.S19StatementsSpine

/-! P390: Taylor estimates for the exponential moments of one row. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P390

theorem exp_taylor (x : ℝ) (n : ℕ) :
    |Real.exp x - ∑ m ∈ Finset.range n, x ^ m / m.factorial| ≤ |x| ^ n * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) n
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  exact h

theorem pow_le_exp {α : ℝ} (hα : 0 < α) (x : ℝ) (j : ℕ) :
    |x| ^ j ≤ (j.factorial * (2 / α) ^ j) * Real.exp (α / 2 * |x|) := by
  have h := Real.pow_div_factorial_le_exp (α / 2 * |x|) (by positivity) j
  have hj : (0 : ℝ) < j.factorial := by positivity
  rw [div_le_iff₀ hj, mul_pow] at h
  have : |x| ^ j = (2 / α) ^ j * ((α / 2) ^ j * |x| ^ j) := by
    rw [← mul_assoc, ← mul_pow]; field_simp; simp
  rw [this]
  calc _ ≤ (2 / α) ^ j * (Real.exp (α / 2 * |x|) * j.factorial) := by gcongr
    _ = _ := by ring

section row
variable {ι : Type*} {a l : ι → ℝ} {α C : ℝ}

theorem row_summable (ha : ∀ i, 0 ≤ a i) (hs : Summable fun i => a i * Real.exp (α * |l i|))
    {f : ι → ℝ} {M : ℝ} (hf : ∀ i, |f i| ≤ M * Real.exp (α * |l i|)) :
    Summable fun i => a i * f i := by
  refine Summable.of_norm_bounded (hs.mul_left M) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha i)]
  calc _ ≤ a i * (M * Real.exp (α * |l i|)) := by have := ha i; have := hf i; gcongr
    _ = _ := by ring

theorem exp_mul_le {t s x : ℝ} (h : |t| ≤ s) : Real.exp (t * x) ≤ Real.exp (s * |x|) := by
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  gcongr

variable (hα : 0 < α) (ha : ∀ i, 0 ≤ a i) (hs : Summable fun i => a i * Real.exp (α * |l i|))
  (hC : ∑' i, a i * Real.exp (α * |l i|) ≤ C)
include ha hs in
theorem sm_exp {t : ℝ} (ht : |t| ≤ α) : Summable fun i => a i * Real.exp (t * l i) :=
  row_summable ha hs (M := 1) fun i => by
    rw [abs_of_pos (Real.exp_pos _), one_mul]; exact exp_mul_le ht

include ha hs hC in
theorem Z_le {t : ℝ} (ht : |t| ≤ α) : ∑' i, a i * Real.exp (t * l i) ≤ C := by
  refine (Summable.tsum_le_tsum (fun i => ?_) (sm_exp ha hs ht) hs).trans hC
  exact mul_le_mul_of_nonneg_left (exp_mul_le ht) (ha i)

include hα ha hs

theorem sm_pow_exp (j : ℕ) {t : ℝ} (ht : |t| ≤ α / 2) :
    Summable fun i => a i * (l i ^ j * Real.exp (t * l i)) := by
  refine row_summable ha hs (M := j.factorial * (2 / α) ^ j) fun i => ?_
  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ ((j.factorial * (2 / α) ^ j) * Real.exp (α / 2 * |l i|)) *
        Real.exp (α / 2 * |l i|) := by
        exact mul_le_mul (pow_le_exp hα _ j) (exp_mul_le ht) (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem sm_pow (j : ℕ) : Summable fun i => a i * l i ^ j := by
  simpa using sm_pow_exp hα ha hs j (t := 0) (by simpa using (half_pos hα).le)

include hC

/-- Second-order lower bound of the normalizer. -/
theorem Z_ge {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ α / 2) :
    (∑' i, a i * l i ^ 0) + t * (∑' i, a i * l i ^ 1) + t ^ 2 / 2 * (∑' i, a i * l i ^ 2) -
      t ^ 3 * (6 * (2 / α) ^ 3) * C ≤ ∑' i, a i * Real.exp (t * l i) := by
  have ht' : |t| ≤ α := by rw [abs_of_nonneg h0]; linarith
  have s0 := sm_pow hα ha hs 0
  have s1 := (sm_pow hα ha hs 1).mul_left t
  have s2 := (sm_pow hα ha hs 2).mul_left (t ^ 2 / 2)
  have s3 := hs.mul_left (t ^ 3 * (6 * (2 / α) ^ 3))
  have h1 : (∑' i, a i * l i ^ 0) + t * (∑' i, a i * l i ^ 1) +
      t ^ 2 / 2 * (∑' i, a i * l i ^ 2) - t ^ 3 * (6 * (2 / α) ^ 3) *
        (∑' i, a i * Real.exp (α * |l i|)) ≤ ∑' i, a i * Real.exp (t * l i) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← s0.tsum_add s1,
      ← (s0.add s1).tsum_add s2, ← ((s0.add s1).add s2).tsum_sub s3]
    refine Summable.tsum_le_tsum (fun i => ?_) (((s0.add s1).add s2).sub s3)
      (sm_exp ha hs ht')
    have hT := (abs_le.1 (exp_taylor (t * l i) 3)).1
    have hP := pow_le_exp hα (l i) 3
    have hE := exp_mul_le (x := |l i|) (t := t) (s := α / 2) (by rwa [abs_of_nonneg h0])
    rw [abs_abs] at hE
    have hR : |t * l i| ^ 3 * Real.exp |t * l i| ≤
        t ^ 3 * (6 * (2 / α) ^ 3) * Real.exp (α * |l i|) := by
      rw [abs_mul, abs_of_nonneg h0, mul_pow]
      calc _ ≤ t ^ 3 * (((Nat.factorial 3 : ℕ) * (2 / α) ^ 3) * Real.exp (α / 2 * |l i|)) *
            Real.exp (α / 2 * |l i|) := by gcongr
        _ = t ^ 3 * (6 * (2 / α) ^ 3) *
            (Real.exp (α / 2 * |l i|) * Real.exp (α / 2 * |l i|)) := by
              norm_num [Nat.factorial]; ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hT
    norm_num [-abs_mul] at hT
    have : 1 + t * l i + (t * l i) ^ 2 / 2 - t ^ 3 * (6 * (2 / α) ^ 3) * Real.exp (α * |l i|) ≤
        Real.exp (t * l i) := by linarith
    calc _ = a i * (1 + t * l i + (t * l i) ^ 2 / 2 -
          t ^ 3 * (6 * (2 / α) ^ 3) * Real.exp (α * |l i|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (ha i)
  have : 0 ≤ t ^ 3 * (6 * (2 / α) ^ 3) := by positivity
  nlinarith

/-- First-order lower bound of the derivative of the normalizer. -/
theorem N_ge {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ α / 2) :
    (∑' i, a i * l i ^ 1) + t * (∑' i, a i * l i ^ 2) - t ^ 2 * (6 * (2 / α) ^ 3) * C ≤
      ∑' i, a i * (l i ^ 1 * Real.exp (t * l i)) := by
  have ht' : |t| ≤ α / 2 := by rwa [abs_of_nonneg h0]
  have s1 := sm_pow hα ha hs 1
  have s2 := (sm_pow hα ha hs 2).mul_left t
  have s3 := hs.mul_left (t ^ 2 * (6 * (2 / α) ^ 3))
  have h1 : (∑' i, a i * l i ^ 1) + t * (∑' i, a i * l i ^ 2) - t ^ 2 * (6 * (2 / α) ^ 3) *
        (∑' i, a i * Real.exp (α * |l i|)) ≤ ∑' i, a i * (l i ^ 1 * Real.exp (t * l i)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← s1.tsum_add s2, ← (s1.add s2).tsum_sub s3]
    refine Summable.tsum_le_tsum (fun i => ?_) ((s1.add s2).sub s3) (sm_pow_exp hα ha hs 1 ht')
    have hT := exp_taylor (t * l i) 2
    have hP := pow_le_exp hα (l i) 3
    have hE := exp_mul_le (x := |l i|) (t := t) (s := α / 2) ht'
    rw [abs_abs] at hE
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hT
    norm_num [-abs_mul] at hT
    have hR : |l i * (Real.exp (t * l i) - (1 + t * l i))| ≤
        t ^ 2 * (6 * (2 / α) ^ 3) * Real.exp (α * |l i|) := by
      rw [abs_mul]
      calc _ ≤ |l i| * ((t * l i) ^ 2 * Real.exp |t * l i|) := by gcongr
        _ = t ^ 2 * |l i| ^ 3 * Real.exp (t * |l i|) := by
            rw [abs_mul, abs_of_nonneg h0, mul_pow, ← sq_abs (l i)]; ring
        _ ≤ t ^ 2 * (((Nat.factorial 3 : ℕ) * (2 / α) ^ 3) * Real.exp (α / 2 * |l i|)) *
            Real.exp (α / 2 * |l i|) := by gcongr
        _ = t ^ 2 * (6 * (2 / α) ^ 3) *
            (Real.exp (α / 2 * |l i|) * Real.exp (α / 2 * |l i|)) := by
              norm_num [Nat.factorial]; ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    have := (abs_le.1 hR).1
    calc _ = a i * (l i + t * l i ^ 2 - t ^ 2 * (6 * (2 / α) ^ 3) * Real.exp (α * |l i|)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (ha i)
  have : 0 ≤ t ^ 2 * (6 * (2 / α) ^ 3) := by positivity
  nlinarith

/-- Effect of a small negative exponential of the increment. -/
theorem Z_sub {t u : ℝ} (h0 : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ α / 4) :
    ∑' i, a i * Real.exp ((t - u) * l i) ≤ (∑' i, a i * Real.exp (t * l i)) -
      u * (∑' i, a i * (l i ^ 1 * Real.exp (t * l i))) + u ^ 2 * (2 * (2 / α) ^ 2) * C := by
  have h0t : 0 ≤ t := h0.trans hut
  have s0 := sm_exp ha hs (t := t) (by rw [abs_of_nonneg h0t]; linarith)
  have s1 := (sm_pow_exp hα ha hs 1 (t := t) (by rw [abs_of_nonneg h0t]; linarith)).mul_left u
  have s3 := hs.mul_left (u ^ 2 * (2 * (2 / α) ^ 2))
  have h1 : ∑' i, a i * Real.exp ((t - u) * l i) ≤ (∑' i, a i * Real.exp (t * l i)) -
      u * (∑' i, a i * (l i ^ 1 * Real.exp (t * l i))) + u ^ 2 * (2 * (2 / α) ^ 2) *
        (∑' i, a i * Real.exp (α * |l i|)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← s0.tsum_sub s1, ← (s0.sub s1).tsum_add s3]
    refine Summable.tsum_le_tsum (fun i => ?_)
      (sm_exp ha hs (by rw [abs_of_nonneg (by linarith)]; linarith)) ((s0.sub s1).add s3)
    have hT := (abs_le.1 (exp_taylor (-(u * l i)) 2)).2
    have hP := pow_le_exp hα (l i) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hT
    norm_num [-abs_mul] at hT
    have hE1 := exp_mul_le (x := l i) (t := t) (s := α / 4) (by rwa [abs_of_nonneg h0t])
    have hE2 := exp_mul_le (x := |l i|) (t := u) (s := α / 4)
      (by rw [abs_of_nonneg h0]; linarith)
    rw [abs_abs] at hE2
    have hR : Real.exp (t * l i) * ((u * l i) ^ 2 * Real.exp |u * l i|) ≤
        u ^ 2 * (2 * (2 / α) ^ 2) * Real.exp (α * |l i|) := by
      calc _ = u ^ 2 * |l i| ^ 2 * Real.exp (t * l i) * Real.exp (u * |l i|) := by
            rw [abs_mul, abs_of_nonneg h0, mul_pow, sq_abs]; ring
        _ ≤ u ^ 2 * (((Nat.factorial 2 : ℕ) * (2 / α) ^ 2) * Real.exp (α / 2 * |l i|)) *
            Real.exp (α / 4 * |l i|) * Real.exp (α / 4 * |l i|) := by gcongr
        _ = u ^ 2 * (2 * (2 / α) ^ 2) * (Real.exp (α / 2 * |l i|) *
            Real.exp (α / 4 * |l i|) * Real.exp (α / 4 * |l i|)) := by
              norm_num [Nat.factorial]; ring
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hsplit : Real.exp ((t - u) * l i) = Real.exp (t * l i) * Real.exp (-(u * l i)) := by
      rw [← Real.exp_add]; ring_nf
    have : Real.exp ((t - u) * l i) ≤ Real.exp (t * l i) - u * (l i * Real.exp (t * l i)) +
        u ^ 2 * (2 * (2 / α) ^ 2) * Real.exp (α * |l i|) := by
      rw [hsplit]
      have hpos := Real.exp_pos (t * l i)
      nlinarith [mul_le_mul_of_nonneg_left hT hpos.le]
    calc _ ≤ a i * (Real.exp (t * l i) - u * (l i * Real.exp (t * l i)) +
        u ^ 2 * (2 * (2 / α) ^ 2) * Real.exp (α * |l i|)) :=
          mul_le_mul_of_nonneg_left this (ha i)
      _ = _ := by ring
  have : 0 ≤ u ^ 2 * (2 * (2 / α) ^ 2) := by positivity
  nlinarith

end row
end CriticalFK.P390
