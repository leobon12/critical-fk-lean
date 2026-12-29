import CriticalFK.P33Sums
import CriticalFK.P33Defs

/-! The class `LogTail` is not empty. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace CriticalFK.P33.Witness
open CriticalFK.P33

lemma ell_le {k : ℕ} (hk : 0 < k) : ell k ≤ 2 * (1 / (k : ℝ) ^ (3 / 2 : ℝ)) := by
  have h0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : Real.log k ≤ (k : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div h0.le (by norm_num)
  unfold ell
  have e : (k : ℝ) ^ 2 = (k : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add h0, ← Real.rpow_natCast]; norm_num
  have h2 : 0 < (k : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have h3 : 0 < (k : ℝ) ^ (1 / 2 : ℝ) := by positivity
  rw [e, div_le_iff₀ (by positivity)]
  calc _ ≤ _ := h1
    _ = _ := by field_simp

lemma summable_ell : Summable ell := by
  refine Summable.of_nonneg_of_le ell_nonneg (f := fun k : ℕ => 2 * (1 / (k : ℝ) ^ (3 / 2 : ℝ)))
    (fun k => ?_) ((Real.summable_one_div_nat_rpow.2 (by norm_num)).mul_left 2)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ell]
  · exact ell_le hk

/-- The tail is started at `N`. -/
def tail (N k : ℕ) : ℝ := if N ≤ k then ell k / Real.pi ^ 2 else 0

lemma tail_nonneg (N k : ℕ) : 0 ≤ tail N k := by
  unfold tail; split_ifs
  · exact div_nonneg (ell_nonneg k) (by positivity)
  · exact le_rfl

lemma summable_tail (N : ℕ) : Summable (tail N) := by
  refine (summable_ell.div_const (Real.pi ^ 2)).of_nonneg_of_le (tail_nonneg N) fun k => ?_
  unfold tail; split_ifs
  · exact le_rfl
  · exact div_nonneg (ell_nonneg k) (by positivity)

lemma exists_small : ∃ N : ℕ, 1 ≤ N ∧ ∑' k, tail N k ≤ 1 / 4 := by
  have hs := summable_ell.div_const (Real.pi ^ 2)
  have h := (tendsto_sum_nat_add fun k => ell k / Real.pi ^ 2).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨N, h1, h2⟩ := (h.and (eventually_ge_atTop 1)).exists
  refine ⟨N, h2, ?_⟩
  rw [← (summable_tail N).sum_add_tsum_nat_add N]
  have e1 : ∑ i ∈ Finset.range N, tail N i = 0 := Finset.sum_eq_zero fun i hi => by
    unfold tail; exact ite_eq_right (by simpa using hi)
  have e2 : ∀ i, tail N (i + N) = ell (i + N) / Real.pi ^ 2 := fun i => by
    unfold tail; exact ite_eq_left (by omega)
  rw [e1, zero_add, tsum_congr e2]; exact h1.le

/-- Symmetric weight with the prescribed tail; the rest of the mass sits at zero. -/
def weight (N : ℕ) (d : ℤ) : ℝ :=
  tail N d.natAbs + if d = 0 then 1 / 2 - 2 * ∑' k, tail N k else 0

lemma tail_zero {N : ℕ} (hN : 1 ≤ N) : tail N 0 = 0 := by
  unfold tail; exact ite_eq_right (by omega)

lemma logTail_weight {N : ℕ} (hN : 1 ≤ N) (hs : ∑' k, tail N k ≤ 1 / 4) : LogTail (weight N) := by
  have hcast : ∀ k : ℕ, k ≠ 0 → weight N k = tail N k ∧ weight N (-(k : ℤ)) = tail N k := by
    intro k hk
    constructor <;> unfold weight
    · rw [ite_eq_right (by exact_mod_cast hk), add_zero, Int.natAbs_natCast]
    · rw [ite_eq_right (by simpa using hk), add_zero, Int.natAbs_neg, Int.natAbs_natCast]
  have hlim : Tendsto (fun k : ℕ => tail N k / (Real.log k / (Real.pi ^ 2 * (k : ℝ) ^ 2)))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with k h1 h2
    have h3 : 0 < Real.log k := Real.log_pos (by exact_mod_cast h2)
    have h4 : (0 : ℝ) < k := by positivity
    unfold tail ell
    rw [ite_eq_left h1]
    field_simp
  refine ⟨fun d => ?_, ?_, ?_, ?_, 0, fun K => ?_⟩
  · unfold weight
    refine add_nonneg (tail_nonneg _ _) ?_
    split_ifs
    · linarith
    · exact le_rfl
  · have ht := (summable_tail N).hasSum
    have h1 : HasSum (fun d : ℤ => tail N d.natAbs) (∑' k, tail N k + ∑' k, tail N k - tail N 0) :=
      HasSum.of_nat_of_neg (f := fun d : ℤ => tail N d.natAbs) (by simpa using ht) (by simpa using ht)
    have h2 := h1.add (hasSum_ite_eq (0 : ℤ) (1 / 2 - 2 * ∑' k, tail N k))
    have e : ∑' k, tail N k + ∑' k, tail N k - tail N 0 + (1 / 2 - 2 * ∑' k, tail N k) = 1 / 2 := by
      rw [tail_zero hN]; ring
    rw [e] at h2
    exact h2
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [(hcast k (by omega)).1]
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [(hcast k (by omega)).2]
  · have hodd : ∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * weight N d =
        -∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * weight N d := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun d => -d) (fun d => -d) ?_ ?_ ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_Icc] at *; omega
      · intro d hd; rw [Finset.mem_Icc] at *; omega
      · intro d _; exact neg_neg d
      · intro d _; exact neg_neg d
      · intro d _
        have : weight N (-d) = weight N d := by unfold weight; simp
        rw [this]; push_cast; ring
    have : ∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * weight N d = 0 := by linarith
    rw [this, abs_zero]

end CriticalFK.P33.Witness

theorem CriticalFK.P33.logTail_nonempty : ∃ w : ℤ → ℝ, CriticalFK.P33.LogTail w := by
  obtain ⟨N, h1, h2⟩ := CriticalFK.P33.Witness.exists_small
  exact ⟨_, CriticalFK.P33.Witness.logTail_weight h1 h2⟩
