import CriticalFK.P1311Slices
import CriticalFK.P84Laws

/-! P1311: a uniform ring word rarely has an unbalanced prefix (exponential moments of a sum of signs). -/
noncomputable section
open Finset Real MeasureTheory
open scoped ENNReal
open scoped Classical
namespace CriticalFK.P1311
open S03

theorem pre_sum {N : ℕ} (w : Fin N → Bool) {m : ℕ} (hm : m ≤ N) :
    (pre w m : ℝ) = ∑ i : Fin N, if i.val < m then (sg (w i) : ℝ) else 0 := by
  have h1 : ∑ i : Fin N, (if i.val < m then (sg (w i) : ℝ) else 0) =
      ∑ j ∈ range N, if j < m then (if h : j < N then (sg (w ⟨j, h⟩) : ℝ) else 0) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j < m then (if h : j < N then (sg (w ⟨j, h⟩) : ℝ) else 0) else 0)]
    exact sum_congr rfl fun i _ => by simp
  rw [h1, pre, ← sum_filter]
  push_cast
  refine sum_congr ?_ fun j _ => ?_
  · ext j; simp only [mem_range, mem_filter]; omega
  · split_ifs <;> simp

theorem moment {N m : ℕ} (hm : m ≤ N) (t : ℝ) :
    ∑ w : Fin N → Bool, exp (t * pre w m) ≤ 2 ^ N * exp (N * (t ^ 2 / 2)) := by
  have h1 : ∀ w : Fin N → Bool, exp (t * pre w m) = ∏ i : Fin N, exp (if i.val < m then t * sg (w i) else 0) := fun w => by
    rw [pre_sum w hm, mul_sum, exp_sum]
    exact prod_congr rfl fun i _ => by split_ifs <;> simp
  have h2 : ∑ w : Fin N → Bool, ∏ i : Fin N, exp (if i.val < m then t * sg (w i) else 0) =
      ∏ i : Fin N, ∑ b : Bool, exp (if i.val < m then t * sg b else 0) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_congr rfl fun w _ => h1 w, h2]
  have h3 : ∀ i ∈ (univ : Finset (Fin N)), ∑ b : Bool, exp (if i.val < m then t * sg b else 0) ≤ 2 * exp (t ^ 2 / 2) := fun i _ => by
    rw [Fintype.sum_bool]
    split_ifs
    · have := cosh_le_exp_half_sq t
      rw [cosh_eq] at this
      simp only [sg]; push_cast; simp only [mul_one, mul_neg]
      linarith
    · have := one_le_exp (show 0 ≤ t ^ 2 / 2 by positivity)
      rw [exp_zero]; linarith
  refine (prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => (exp_pos _).le) h3).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← exp_nat_mul]

/-- The number of words with a bad prefix. -/
theorem bad_count {N : ℕ} (hN : 0 < N) {d : ℝ} (hd : 0 ≤ d) :
    ((univ.filter fun w : Fin N → Bool => PreBad d w).card : ℝ) ≤ 2 ^ N * (2 * (N + 1) * exp (-(d ^ 2 / (2 * N)))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have one : ∀ m ≤ N, ((univ.filter fun w : Fin N → Bool => d ≤ |(pre w m : ℝ)|).card : ℝ) ≤ 2 ^ N * (2 * exp (-(d ^ 2 / (2 * N)))) := by
    intro m hm
    set t := d / N with ht
    have ht0 : 0 ≤ t := by positivity
    have h1 : ((univ.filter fun w : Fin N → Bool => d ≤ |(pre w m : ℝ)|).card : ℝ) * exp (t * d) ≤
        ∑ w : Fin N → Bool, (exp (t * pre w m) + exp (-t * pre w m)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun w hw => ?_).trans (sum_le_univ_sum_of_nonneg fun w => by positivity)
      have h2 : d ≤ |(pre w m : ℝ)| := (mem_filter.1 hw).2
      rcases le_abs.1 h2 with h3 | h3
      · have := exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 ht0)
        linarith [exp_pos (-t * pre w m)]
      · have h4 := exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 ht0)
        rw [show t * -(pre w m : ℝ) = -t * pre w m by ring] at h4
        linarith [exp_pos (t * pre w m)]
    rw [sum_add_distrib] at h1
    have h2 := moment hm t
    have h3 := moment hm (-t)
    rw [neg_sq] at h3
    have h4 : ((univ.filter fun w : Fin N → Bool => d ≤ |(pre w m : ℝ)|).card : ℝ) * exp (t * d) ≤
        2 ^ N * (2 * exp (N * (t ^ 2 / 2))) := by linarith
    have h5 : exp (-(d ^ 2 / (2 * N))) * exp (t * d) = exp (N * (t ^ 2 / 2)) := by
      rw [← exp_add]; congr 1; rw [ht]; field_simp; ring
    rw [← h5] at h4
    refine le_of_mul_le_mul_right (h4.trans_eq ?_) (exp_pos (t * d))
    ring
  have h1 : (univ.filter fun w : Fin N → Bool => PreBad d w) ⊆
      (range (N + 1)).biUnion fun m => univ.filter fun w : Fin N → Bool => d ≤ |(pre w m : ℝ)| := by
    intro w hw
    obtain ⟨m, hm, h⟩ := (mem_filter.1 hw).2
    exact mem_biUnion.2 ⟨m, mem_range.2 (by omega), mem_filter.2 ⟨mem_univ _, h⟩⟩
  have h2 : ((univ.filter fun w : Fin N → Bool => PreBad d w).card : ℝ) ≤
      ∑ m ∈ range (N + 1), ((univ.filter fun w : Fin N → Bool => d ≤ |(pre w m : ℝ)|).card : ℝ) := by
    exact_mod_cast (card_le_card h1).trans card_biUnion_le
  refine h2.trans ((sum_le_sum fun m hm => one m (by have := mem_range.1 hm; omega)).trans_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- The ring kernel times the proportion of bad words. -/
theorem kernel_bad {k l : ℕ} (hN : 0 < k + l) {d : ℝ} (hd : 0 ≤ d) :
    ENNReal.ofReal (ringKernel k l) * ringWordLaw k l {w | PreBad d w.val} ≤
      ENNReal.ofReal (2 * (((k + l : ℕ) : ℝ) + 1) * exp (-(d ^ 2 / (2 * ((k + l : ℕ) : ℝ))))) := by
  set c := Fintype.card (RingWord k l) with hc
  have hc0 : (0 : ℝ) < c := by exact_mod_cast P84.word_card_pos k l
  set b := (univ.filter fun w : RingWord k l => PreBad d w.val).card with hb
  have e1 : ringWordLaw k l {w | PreBad d w.val} = ENNReal.ofReal ((b : ℝ) / c) := by
    rw [ringWordLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
      sum_congr rfl fun w _ => Measure.dirac_apply' w (MeasurableSpace.measurableSet_top : MeasurableSet[⊤] {w : RingWord k l | PreBad d w.val})]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, sum_boole]
    rw [← hb, ← hc, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hc0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hk : ringKernel k l = c / 2 ^ (k + l) := by
    rw [hc, P161.card_ringWord, ringKernel, one_div, inv_pow, div_eq_mul_inv]
  rw [e1, ← ENNReal.ofReal_mul (by rw [hk]; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (b : ℝ) ≤ ((univ.filter fun w : Fin (k + l) → Bool => PreBad d w).card : ℝ) := by
    have : b ≤ (univ.filter fun w : Fin (k + l) → Bool => PreBad d w).card :=
      card_le_card_of_injOn Subtype.val (fun w hw => by
        have := (mem_filter.1 (mem_coe.1 hw)).2
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this⟩)) Subtype.val_injective.injOn
    exact_mod_cast this
  have h2 := h1.trans (bad_count hN hd)
  rw [hk, div_mul_div_comm, mul_comm (c : ℝ), mul_div_mul_right _ _ hc0.ne', div_le_iff₀ (by positivity)]
  linarith

end CriticalFK.P1311
