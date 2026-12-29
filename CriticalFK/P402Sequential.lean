import CriticalFK.F10FiniteMass
import Mathlib.Analysis.SpecialFunctions.Exp

/-! P402: running maxima with restarts, by one exponential supermartingale.
`gap` is (running maximum minus position) since the last restart, `inc` the
increase of the running maximum in one step, `tot` the sum of all increases. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.P402

def gap (Q : ℕ → Prop) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max ((if Q k then 0 else gap Q x k) - x k) 0

def start (Q : ℕ → Prop) (x : ℕ → ℝ) (k : ℕ) : ℝ := if Q k then 0 else gap Q x k
def inc (Q : ℕ → Prop) (x : ℕ → ℝ) (k : ℕ) : ℝ := max (x k - start Q x k) 0
def tot (Q : ℕ → Prop) (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, inc Q x k
def pot (Q : ℕ → Prop) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.exp (tot Q x n / 2) * (1 + Real.exp (-gap Q x n))

variable {Q : ℕ → Prop} {x : ℕ → ℝ}

theorem gap_nonneg (k : ℕ) : 0 ≤ gap Q x k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

theorem inc_nonneg (j : ℕ) : 0 ≤ inc Q x j := by unfold inc; exact le_max_right _ _

theorem gap_succ (k : ℕ) : gap Q x (k + 1) = start Q x k - x k + inc Q x k := by
  change max (start Q x k - x k) 0 = _
  unfold inc
  rcases le_total (x k) (start Q x k) with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

theorem gap_congr {y : ℕ → ℝ} {n : ℕ} (h : ∀ k < n, x k = y k) : gap Q x n = gap Q y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gap, ih fun k hk => h k (by omega), h n (by omega)]

theorem inc_congr {y : ℕ → ℝ} {n : ℕ} (h : ∀ k ≤ n, x k = y k) : inc Q x n = inc Q y n := by
  simp only [inc, start, gap_congr fun k hk => h k (le_of_lt hk), h n le_rfl]

theorem tot_congr {y : ℕ → ℝ} {n : ℕ} (h : ∀ k < n, x k = y k) : tot Q x n = tot Q y n :=
  Finset.sum_congr rfl fun k hk => inc_congr fun j hj =>
    h j (lt_of_le_of_lt hj (Finset.mem_range.1 hk))

theorem pot_succ (n : ℕ) : pot Q x (n + 1) ≤ Real.exp (tot Q x n / 2) *
    (1 + Real.exp (-start Q x n) * Real.exp (x n)) := by
  unfold pot tot
  rw [Finset.sum_range_succ, add_div, Real.exp_add, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  change _ * (1 + Real.exp (-max (start Q x n - x n) 0)) ≤ _
  unfold inc
  rcases le_total (x n) (start Q x n) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    simp [sub_eq_add_neg, add_comm]
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    have h2 : Real.exp (-start Q x n + x n) = Real.exp ((x n - start Q x n) / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2, neg_zero, Real.exp_zero]
    nlinarith [sq_nonneg (Real.exp ((x n - start Q x n) / 2) - 1)]

/-- The partial sums weighted by a function which is constant between restarts
are bounded by the weighted increases of the maximum. -/
theorem weighted_sum_le {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hc : ∀ k, ¬ Q (k + 1) → p (k + 1) = p k) {a : ℕ} (ha : Q a) (t : ℕ) :
    (∑ k ∈ Finset.Ico a (a + t), p k * x k) ≤ ∑ k ∈ Finset.Ico a (a + t), p k * inc Q x k := by
  have key : ∀ t, (∑ k ∈ Finset.Ico a (a + t + 1), p k * x k) + p (a + t) * gap Q x (a + t + 1) ≤
      ∑ k ∈ Finset.Ico a (a + t + 1), p k * inc Q x k := by
    intro t
    induction t with
    | zero => simp [gap_succ, start, ha]; linarith
    | succ t ih =>
      rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (b := a + (t + 1)) (by omega)]
      rw [gap_succ (a + (t + 1))]
      have hs : p (a + (t + 1)) * start Q x (a + (t + 1)) ≤ p (a + t) * gap Q x (a + t + 1) := by
        unfold start
        split_ifs with h
        · rw [mul_zero]; exact mul_nonneg (hp _) (gap_nonneg _)
        · exact (congrArg (· * _) (hc (a + t) h)).le
      have := ih
      rw [show a + t + 1 = a + (t + 1) by ring] at this hs
      nlinarith
  cases t with
  | zero => simp
  | succ t =>
    have := mul_nonneg (hp (a + t)) (gap_nonneg (Q := Q) (x := x) (a + t + 1))
    have := key t
    rw [← add_assoc]; linarith

variable {α : Type*}

/-- Read a finite word through step functions, zero after the end. -/
def ext (ξ : ℕ → α → ℝ) {n : ℕ} (w : Fin n → α) (k : ℕ) : ℝ :=
  if h : k < n then ξ k (w ⟨k, h⟩) else 0

/-- The exponential moment of the restarted maxima. -/
theorem pot_moment (q : ℕ → α → ℝ≥0∞) (ξ : ℕ → α → ℝ) (κ : ℕ → ℝ) (n : ℕ)
    (hq : ∀ k < n, ∑' a, q k a ≤ 1) (hκ : ∀ k < n, 0 ≤ κ k)
    (hm : ∀ k < n, ∑' a, q k a * ENNReal.ofReal (Real.exp (ξ k a)) ≤
      ENNReal.ofReal (Real.exp (κ k))) :
    ∑' w : Fin n → α, (∏ i : Fin n, q i (w i)) * ENNReal.ofReal (pot Q (ext ξ w) n) ≤
      ENNReal.ofReal (2 * ∏ k ∈ Finset.range n, ((if Q k then 2 else 1) * Real.exp (κ k))) := by
  induction n with
  | zero => simp [pot, tot, gap]; norm_num
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => α).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
    set f : ℝ := (if Q n then 2 else 1) * Real.exp (κ n) with hf
    have hf0 : 0 ≤ f := by rw [hf]; split_ifs <;> positivity
    have step : ∀ w : Fin n → α, ∑' a : α,
        (∏ i : Fin (n + 1), q i (Fin.snoc (α := fun _ => α) w a i)) *
          ENNReal.ofReal (pot Q (ext ξ (Fin.snoc (α := fun _ => α) w a)) (n + 1)) ≤
        ENNReal.ofReal f * ((∏ i : Fin n, q i (w i)) * ENNReal.ofReal (pot Q (ext ξ w) n)) := by
      intro w
      set S := start Q (ext ξ w) n
      set T := tot Q (ext ξ w) n
      have hlow : ∀ a, ∀ k < n, ext ξ (Fin.snoc (α := fun _ => α) w a) k = ext ξ w k := by
        intro a k hk
        simp only [ext, hk, Nat.lt_succ_of_lt hk, dite_eq_left]
        congr 1
        exact Fin.snoc_castSucc (α := fun _ => α) a w ⟨k, hk⟩
      have hlast : ∀ a, ext ξ (Fin.snoc (α := fun _ => α) w a) n = ξ n a := by
        intro a
        simp only [ext, Nat.lt_succ_self, dite_eq_left]
        congr 1
        exact Fin.snoc_last (α := fun _ => α) a w
      have hpt : ∀ a, (∏ i : Fin (n + 1), q i (Fin.snoc (α := fun _ => α) w a i)) *
          ENNReal.ofReal (pot Q (ext ξ (Fin.snoc (α := fun _ => α) w a)) (n + 1)) ≤
          (∏ i : Fin n, q i (w i)) * ENNReal.ofReal (Real.exp (T / 2)) *
          (q n a + ENNReal.ofReal (Real.exp (-S)) * (q n a * ENNReal.ofReal (Real.exp (ξ n a)))) := by
        intro a
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        have h := pot_succ (Q := Q) (x := ext ξ (Fin.snoc (α := fun _ => α) w a)) n
        rw [tot_congr (hlow a), start, gap_congr (hlow a), hlast] at h
        change _ ≤ Real.exp (T / 2) * (1 + Real.exp (-S) * _) at h
        calc _ ≤ (∏ i : Fin n, q i (w i)) * q n a * ENNReal.ofReal (Real.exp (T / 2) *
              (1 + Real.exp (-S) * Real.exp (ξ n a))) := by gcongr
          _ = _ := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
              ENNReal.ofReal_add zero_le_one (by positivity),
              ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_one]
            ring
      refine (ENNReal.tsum_le_tsum hpt).trans ?_
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
      have hb : (∑' a, q n a) + ENNReal.ofReal (Real.exp (-S)) *
          ∑' a, q n a * ENNReal.ofReal (Real.exp (ξ n a)) ≤
          ENNReal.ofReal (f * (1 + Real.exp (-gap Q (ext ξ w) n))) := by
        refine (add_le_add (hq n (by omega)) (mul_le_mul_right (hm n (by omega)) _)).trans ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add zero_le_one (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h1 := Real.one_le_exp (hκ n (by omega))
        have h2 := Real.exp_pos (-gap Q (ext ξ w) n)
        simp only [S, hf, start]
        split_ifs
        · simp only [neg_zero, Real.exp_zero, one_mul]
          nlinarith [mul_pos h2 (Real.exp_pos (κ n))]
        · nlinarith
      refine (mul_le_mul_right hb _).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul hf0, pot, ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring
    refine (ENNReal.tsum_le_tsum step).trans ?_
    rw [ENNReal.tsum_mul_left, Finset.prod_range_succ, ← mul_assoc, mul_comm _ f,
      ENNReal.ofReal_mul hf0]
    exact mul_le_mul_right (ih (fun k hk => hq k (by omega)) (fun k hk => hκ k (by omega))
      (fun k hk => hm k (by omega))) _

theorem tot_moment (q : ℕ → α → ℝ≥0∞) (ξ : ℕ → α → ℝ) (κ : ℕ → ℝ) (n : ℕ)
    (hq : ∀ k < n, ∑' a, q k a ≤ 1) (hκ : ∀ k < n, 0 ≤ κ k)
    (hm : ∀ k < n, ∑' a, q k a * ENNReal.ofReal (Real.exp (ξ k a)) ≤
      ENNReal.ofReal (Real.exp (κ k))) :
    ∑' w : Fin n → α, (∏ i : Fin n, q i (w i)) *
        ENNReal.ofReal (Real.exp (tot Q (ext ξ w) n / 2)) ≤
      ENNReal.ofReal (2 * ∏ k ∈ Finset.range n, ((if Q k then 2 else 1) * Real.exp (κ k))) := by
  refine le_trans (ENNReal.tsum_le_tsum fun w => ?_) (pot_moment q ξ κ n hq hκ hm)
  gcongr
  exact le_mul_of_one_le_right (Real.exp_pos _).le (by linarith [Real.exp_pos (-gap Q (ext ξ w) n)])

end CriticalFK.P402
