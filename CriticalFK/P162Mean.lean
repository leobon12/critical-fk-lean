import CriticalFK.P162Tails
import CriticalFK.P162Reference
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-! The bounded signed truncated mean; no first absolute moment is used. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

lemma f_nonneg (n : ℕ) : 0 ≤ S03.f n := by
  have hc := P70.units_constants.2.1.le
  unfold S03.f S03.F
  positivity

lemma gTilde_nonneg (n : ℕ) : 0 ≤ S03.gTilde n := by
  have hc := P70.units_constants.2.1.le
  unfold S03.gTilde S03.g
  positivity

lemma sideWeight_nonneg (d : ℤ) : 0 ≤ sideWeight S03.cStar S03.f S03.gTilde d := by
  unfold sideWeight
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (f_nonneg _)
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (gTilde_nonneg _)) (by norm_num)

lemma summable_sideWeight (h : S08.E5_1) :
    Summable (sideWeight S03.cStar S03.f S03.gTilde) := by
  have ht : (∑' d : ℤ, ENNReal.ofReal (sideWeight S03.cStar S03.f S03.gTilde d)) ≠ ⊤ := by
    rw [h.2.2.2.1]
    norm_num
  simpa only [ENNReal.toReal_ofReal (sideWeight_nonneg _)] using ENNReal.summable_toReal ht

lemma summable_f (h : S08.E5_1) : Summable S03.f := by
  have hi : Function.Injective (fun n : ℕ => -(n : ℤ) - 2) := by
    intro n m he
    dsimp only at he
    omega
  have hh := ((summable_sideWeight h).comp_injective hi).mul_left 8
  simpa only [Function.comp_def, h.1, cStar_inv_sq, mul_assoc,
    show (8 : ℝ) * (1 / 8) = 1 by norm_num, ← mul_assoc, one_mul] using hh

lemma summable_f_difference (h : S08.E5_1) (hs : S03.U3_smooth) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * |S03.f (n + 1) - S03.f n|) := by
  obtain ⟨C, N, hC, hN, hb⟩ := hs.1
  apply Summable.of_norm_bounded_eventually_nat ((summable_f h).mul_left (2 * C))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hN.trans hn)
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    ((n : ℝ) + 1) * |S03.f (n + 1) - S03.f n| ≤
        (2 * n) * (C * S03.f n / n) := by
      gcongr
      · linarith
      · exact (hb n hn).1
    _ = (2 * C) * S03.f n := by field_simp

lemma summable_weighted_shift_difference {f : ℕ → ℝ}
    (hf : Summable (fun n : ℕ => ((n : ℝ) + 1) * |f (n + 1) - f n|)) (r : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * |f (n + r) - f n|) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hh := (summable_nat_add_iff r).2 hf
    apply Summable.of_norm_bounded (hh.add ih)
    intro n
    rw [Real.norm_of_nonneg (by positivity)]
    have ha := abs_sub_le (f (n + (r + 1))) (f (n + r)) (f n)
    calc
      ((n : ℝ) + 1) * |f (n + (r + 1)) - f n| ≤
          ((n : ℝ) + 1) * (|f (n + r + 1) - f (n + r)| + |f (n + r) - f n|) := by
        simpa only [Nat.add_assoc] using mul_le_mul_of_nonneg_left ha (by positivity)
      _ ≤ _ := by
        push_cast
        nlinarith [abs_nonneg (f (n + r + 1) - f (n + r)),
          mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
            (abs_nonneg (f (n + r + 1) - f (n + r)))]

lemma sideWeight_nat (n : ℕ) :
    sideWeight S03.cStar S03.f S03.gTilde n = S03.gTilde (n + 2) / 16 := by
  have hn : ¬ (n : ℤ) ≤ -2 := by omega
  simp only [sideWeight, ite_eq_right hn, cStar_inv_sq]
  rw [show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
  ring

lemma sideWeight_neg_add_two (n : ℕ) :
    sideWeight S03.cStar S03.f S03.gTilde (-((n + 2 : ℕ) : ℤ)) = S03.f n / 8 := by
  have hn : -((n + 2 : ℕ) : ℤ) ≤ -2 := by omega
  simp only [sideWeight, ite_eq_left hn, cStar_inv_sq]
  rw [show -(-((n + 2 : ℕ) : ℤ)) - 2 = (n : ℤ) by omega, Int.toNat_natCast]
  ring

lemma summable_paired_mean (h : S08.E5_1) (hs : S03.U3_smooth) :
    Summable (fun n : ℕ => |(n : ℝ) *
      (sideWeight S03.cStar S03.f S03.gTilde n -
        sideWeight S03.cStar S03.f S03.gTilde (-(n : ℤ)))|) := by
  have hg := ((summable_nat_add_iff 4).2 hs.2.1).div_const 16
  have hf := (summable_weighted_shift_difference (summable_f_difference h hs) 4).mul_left (1/4)
  apply (summable_nat_add_iff 2).1
  apply Summable.of_norm_bounded (hg.add hf)
  intro n
  rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (n + 2)),
    sideWeight_nat, sideWeight_neg_add_two]
  have he : S03.gTilde (n + 2 + 2) / 16 - S03.f n / 8 =
      (S03.gTilde (n + 4) - 2 * S03.f (n + 4)) / 16 +
        (S03.f (n + 4) - S03.f n) / 8 := by
    rw [show n + 2 + 2 = n + 4 by omega]
    ring
  rw [he]
  calc
    ((n + 2 : ℕ) : ℝ) * |(S03.gTilde (n + 4) - 2 * S03.f (n + 4)) / 16 +
        (S03.f (n + 4) - S03.f n) / 8| ≤
      ((n + 2 : ℕ) : ℝ) * (|S03.gTilde (n + 4) - 2 * S03.f (n + 4)| / 16 +
        |S03.f (n + 4) - S03.f n| / 8) := by
      gcongr
      simpa only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16),
        abs_of_pos (by norm_num : (0 : ℝ) < 8)] using abs_add_le
        ((S03.gTilde (n + 4) - 2 * S03.f (n + 4)) / 16)
        ((S03.f (n + 4) - S03.f n) / 8)
    _ ≤ _ := by
      push_cast
      nlinarith [abs_nonneg (S03.gTilde (n + 4) - 2 * S03.f (n + 4)),
        abs_nonneg (S03.f (n + 4) - S03.f n),
        mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
          (abs_nonneg (S03.f (n + 4) - S03.f n))]

lemma signed_symmetric_sum (w : ℤ → ℝ) (K : ℕ) :
    (∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * w d) =
      ∑ n ∈ Finset.range (K + 1), (n : ℝ) * (w n - w (-(n : ℤ))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.cast_succ, Finset.sum_Icc_succ_eq_add_endpoints, ih,
      Finset.sum_range_succ _ (K + 1)]
    push_cast
    ring

theorem bounded_signed_mean (h : S08.E5_1) (hs : S03.U3_smooth) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ,
      |∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (d : ℝ) * sideWeight S03.cStar S03.f S03.gTilde d| ≤ C := by
  let a : ℕ → ℝ := fun n => (n : ℝ) *
    (sideWeight S03.cStar S03.f S03.gTilde n -
      sideWeight S03.cStar S03.f S03.gTilde (-(n : ℤ)))
  have ha : Summable (fun n => |a n|) := summable_paired_mean h hs
  refine ⟨(∑' n, |a n|) + 1, by positivity, fun K => ?_⟩
  rw [signed_symmetric_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((ha.sum_le_tsum (Finset.range (K + 1)) (fun _ _ => abs_nonneg _)).trans (by linarith))

end CriticalFK.P162
