import CriticalFK.P402Sequential
import CriticalFK.P402Paths

/-! P402: the rows are bounded by the restarted maxima and the number of large moves. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.P402
open CriticalFK.S21

/-- One-step process: the truncated increment of side `c`, divided by the cutoff. -/
def stepFn (cov : ℕ → Prop) (p : ℕ → ℝ) (c : Fin 2) (σ : ℝ) (k : ℕ) (a : Fin 2 × ℤ) : ℝ :=
  if cov k then (if a.1 = c ∧ |(a.2 : ℝ)| ≤ p k then (σ / p k) * a.2 else 0) else 0
def bigFn (cov : ℕ → Prop) (p : ℕ → ℝ) (k : ℕ) (a : Fin 2 × ℤ) : ℝ :=
  if cov k then (if p k < |(a.2 : ℝ)| then 1 / 2 else 0) else 0

/-- Sum over the two sides and the two signs of the restarted maxima. -/
def incs (Q cov : ℕ → Prop) (p : ℕ → ℝ) {n : ℕ} (w : Fin n → Fin 2 × ℤ) (c : Fin 2) (k : ℕ) : ℝ :=
  inc Q (ext (stepFn cov p c 1) w) k + inc Q (ext (stepFn cov p c (-1)) w) k

theorem stepFn_eq {cov : ℕ → Prop} {p : ℕ → ℝ} {n : ℕ} (w : Fin n → Fin 2 × ℤ) (c : Fin 2)
    (σ : ℝ) {k : ℕ} (hk : cov k) (hp : 0 < p k) :
    p k * ext (stepFn cov p c σ) w k = σ * (if sz w k ≤ p k then (val w c k : ℝ) else 0) := by
  unfold ext stepFn sz val
  by_cases h : k < n
  · by_cases h1 : (w ⟨k, h⟩).1 = c <;> by_cases h2 : |((w ⟨k, h⟩).2 : ℝ)| ≤ p k <;>
      simp [h, hk, h1, h2]
    field_simp
  · simp [h]

theorem abs_val_le {n : ℕ} (w : Fin n → Fin 2 × ℤ) (c : Fin 2) (k : ℕ) :
    |(val w c k : ℝ)| ≤ sz w k := by
  unfold val sz
  split_ifs <;> simp

/-- All segments of one row. -/
theorem segment_le {Q cov : ℕ → Prop} {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hc : ∀ k, ¬ Q (k + 1) → p (k + 1) = p k) {a b : ℕ} (ha : Q a)
    (hcov : ∀ k ∈ Finset.Ico a b, cov k) {P : ℝ} (hP : ∀ k ∈ Finset.Ico a b, p k ≤ P)
    {n : ℕ} (w : Fin n → Fin 2 × ℤ) (c : Fin 2) {u v : ℕ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    |∑ k ∈ Finset.Ico u v, if sz w k ≤ P then (val w c k : ℝ) else 0| ≤
      ∑ k ∈ Finset.Ico a b, (p k * incs Q cov p w c k +
        if p k < sz w k ∧ sz w k ≤ P then sz w k else 0) := by
  set y : ℕ → ℝ := fun k => if sz w k ≤ p k then (val w c k : ℝ) else 0 with hy
  have hsign : ∀ σ : ℝ, ∀ t, a ≤ t → t ≤ b → σ * ∑ k ∈ Finset.Ico a t, y k ≤
      ∑ k ∈ Finset.Ico a b, p k * inc Q (ext (stepFn cov p c σ) w) k := by
    intro σ t h1 h2
    have h := weighted_sum_le (x := ext (stepFn cov p c σ) w) (fun k => (hp k).le) hc ha (t - a)
    rw [Nat.add_sub_cancel' h1] at h
    rw [Finset.mul_sum]
    calc _ = ∑ k ∈ Finset.Ico a t, p k * ext (stepFn cov p c σ) w k :=
          Finset.sum_congr rfl fun k hk => (stepFn_eq w c σ
            (hcov k (Finset.Ico_subset_Ico_right h2 hk)) (hp k)).symm
      _ ≤ _ := h
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right h2)
          fun k _ _ => mul_nonneg (hp k).le (inc_nonneg k)
  have hsmall : |∑ k ∈ Finset.Ico u v, y k| ≤ ∑ k ∈ Finset.Ico a b, p k * incs Q cov p w c k := by
    have he : ∑ k ∈ Finset.Ico u v, y k =
        ∑ k ∈ Finset.Ico a v, y k - ∑ k ∈ Finset.Ico a u, y k := by
      rw [← Finset.sum_Ico_consecutive _ hu huv, add_sub_cancel_left]
    have h1 := hsign 1 v (hu.trans huv) hv
    have h2 := hsign (-1) v (hu.trans huv) hv
    have h3 := hsign 1 u hu (huv.trans hv)
    have h4 := hsign (-1) u hu (huv.trans hv)
    simp only [incs, mul_add, Finset.sum_add_distrib]
    rw [he, abs_le]
    constructor <;> linarith
  have hbig : |∑ k ∈ Finset.Ico u v, ((if sz w k ≤ P then (val w c k : ℝ) else 0) - y k)| ≤
      ∑ k ∈ Finset.Ico a b, if p k < sz w k ∧ sz w k ≤ P then sz w k else 0 := by
    have hsub : Finset.Ico u v ⊆ Finset.Ico a b := Finset.Ico_subset_Ico hu hv
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k hk => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_)
    · have h1 := hP k (hsub hk)
      have h2 := abs_val_le w c k
      simp only [hy]
      by_cases h3 : sz w k ≤ p k
      · simp [h3, h3.trans h1, not_lt.2 h3]
      · by_cases h4 : sz w k ≤ P
        · simpa [h3, h4, not_le.1 h3] using h2
        · simp [h3, h4]
    · split_ifs with h
      · exact ((hp k).trans h.1).le
      · exact le_rfl
  rw [Finset.sum_add_distrib]
  have : ∑ k ∈ Finset.Ico u v, (if sz w k ≤ P then (val w c k : ℝ) else 0) =
      ∑ k ∈ Finset.Ico u v, y k +
        ∑ k ∈ Finset.Ico u v, ((if sz w k ≤ P then (val w c k : ℝ) else 0) - y k) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]
  exact (abs_add_le _ _).trans (add_le_add hsmall hbig)

/-- Sum over all rows: every restarted maximum and every large move is paid `2 D` times. -/
theorem rows_le {Q cov : ℕ → Prop} {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hc : ∀ k, ¬ Q (k + 1) → p (k + 1) = p k) {m n : ℕ} (a b : Fin m → ℕ) (P : Fin m → ℝ)
    (ha : ∀ e, Q (a e)) (hb : ∀ e, b e ≤ n)
    (hcov : ∀ e, ∀ k ∈ Finset.Ico (a e) (b e), cov k)
    (hP : ∀ e, ∀ k ∈ Finset.Ico (a e) (b e), p k ≤ P e) (hP0 : ∀ e, 0 < P e) {B : ℝ}
    (hrow : ∀ v, 0 ≤ v → ∑ e, (if v ≤ P e then v / P e else 0) ≤ B)
    (w : Fin n → Fin 2 × ℤ) :
    ∑ e, erasureSize (wordPath w) (a e) (b e) (P e) ≤
      B * (∑ c, (tot Q (ext (stepFn cov p c 1) w) n + tot Q (ext (stepFn cov p c (-1)) w) n) +
        2 * ∑ i : Fin n, bigFn cov p i (w i)) := by
  set S : ℕ → ℝ := fun k => ∑ c, incs Q cov p w c k
  have hinc : ∀ c k, 0 ≤ incs Q cov p w c k := fun c k => add_nonneg (inc_nonneg k) (inc_nonneg k)
  have hS : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg fun c _ => hinc c k
  have hsz : ∀ k, 0 ≤ sz w k := fun k => (abs_nonneg _).trans (abs_val_le w 0 k)
  have hB : 0 ≤ B := le_trans (Finset.sum_nonneg fun e _ => by
    split_ifs with h
    · exact div_nonneg le_rfl h
    · exact le_rfl) (hrow 0 le_rfl)
  have h1 : ∀ e, erasureSize (wordPath w) (a e) (b e) (P e) ≤
      ∑ k ∈ Finset.range n, ((if p k ≤ P e then p k / P e else 0) * S k +
        if cov k ∧ p k < sz w k then (if sz w k ≤ P e then sz w k / P e else 0) else 0) := by
    intro e
    have hterm : ∀ k, 0 ≤ p k * S k + if p k < sz w k ∧ sz w k ≤ P e then sz w k else 0 := by
      intro k
      have := mul_nonneg (hp k).le (hS k)
      split_ifs <;> linarith [hsz k]
    have hr := erasedRange_le w (a e) (b e) (P e)
      (∑ k ∈ Finset.Ico (a e) (b e), (p k * S k +
        if p k < sz w k ∧ sz w k ≤ P e then sz w k else 0))
      (Finset.sum_nonneg fun k _ => hterm k) (fun c u v hu huv hv =>
        (segment_le hp hc (ha e) (hcov e) (hP e) w c hu huv hv).trans
          (Finset.sum_le_sum fun k _ => by
            have := mul_le_mul_of_nonneg_left (Finset.single_le_sum
              (f := fun c => incs Q cov p w c k) (fun c _ => hinc c k) (Finset.mem_univ c)) (hp k).le
            simpa [S] using this))
    unfold erasureSize
    refine (div_le_div_of_nonneg_right hr (hP0 e).le).trans ?_
    rw [Finset.sum_div]
    refine (Finset.sum_le_sum fun k hk => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_range.2 ((Finset.mem_Ico.1 hk).2.trans_le (hb e))) fun k _ _ => ?_)
    · have h2 := hP e k hk
      have h3 := hcov e k hk
      simp only [h2, h3, ite_true, true_and]
      by_cases h4 : p k < sz w k <;> by_cases h5 : sz w k ≤ P e <;> simp [h4, h5] <;>
        apply le_of_eq <;> ring
    · refine add_nonneg (mul_nonneg ?_ (hS k)) ?_
      · split_ifs
        · exact div_nonneg (hp k).le (hP0 e).le
        · exact le_rfl
      · split_ifs
        · exact div_nonneg (hsz k) (hP0 e).le
        · exact le_rfl
        · exact le_rfl
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ k ∈ Finset.range n, ∑ e, ((if p k ≤ P e then p k / P e else 0) * S k +
        if cov k ∧ p k < sz w k then (if sz w k ≤ P e then sz w k / P e else 0) else 0) ≤
      B * (S k + 2 * ext (bigFn cov p) w k) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right (hrow _ (hp k).le) (hS k)) ?_
    have hx : 2 * ext (bigFn cov p) w k = if cov k ∧ p k < sz w k then 1 else 0 := by
      unfold ext bigFn sz
      by_cases h3 : cov k <;> by_cases h4 : p k < |((w ⟨k, hk'⟩).2 : ℝ)| <;> simp [hk', h3, h4]
    rw [hx]
    split_ifs
    · simpa using hrow _ (hsz k)
    · simp
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  · simp only [S, incs, tot]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_add_distrib
  · rw [← Fin.sum_univ_eq_sum_range (fun k => ext (bigFn cov p) w k)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [ext]

end CriticalFK.P402
