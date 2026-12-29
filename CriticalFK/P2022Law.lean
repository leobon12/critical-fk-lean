import CriticalFK.P1925Cells

/-! P2022: the law of the letters. A slot has the letter i if it lies well inside of the cell number i, else the letter `none`; the frequencies
of the letters on a long rim are near to the relative lengths of the cells. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2022
open P1925

/-- The slot v lies in the cell i, away from its ends. -/
def InCell (n : ℕ) (e : ℕ → ℝ) (P d : ℝ) (v i : ℕ) : Prop := i < n ∧ e i + d < (v : ℝ) / P ∧ (v : ℝ) / P < e (i + 1) - d

def letter (q n : ℕ) (e : ℕ → ℝ) (P d : ℝ) (v : ℕ) : Option (Fin q) :=
  if h : ∃ i : Fin q, InCell n e P d v i then some h.choose else none

/-- Relative lengths of the cells. -/
def cellLaw (q n : ℕ) (e : ℕ → ℝ) : Option (Fin q) → ℝ
  | none => 0
  | some i => if i.val < n then (e (i + 1) - e i) / e n else 0

variable {q n : ℕ} {e : ℕ → ℝ} {P d : ℝ}

theorem InCell.unique (he : ∀ i < n, e i < e (i + 1)) (hd : 0 ≤ d) {v i i' : ℕ} (h : InCell n e P d v i) (h' : InCell n e P d v i') : i = i' := by
  by_contra hne
  wlog hlt : i < i' generalizing i i'
  · exact this h' h (Ne.symm hne) (by omega)
  have := ends_mono he (show i + 1 ≤ i' from hlt) h'.1.le
  linarith [h.2.2, h'.2.1]

theorem letter_some (he : ∀ i < n, e i < e (i + 1)) (hd : 0 ≤ d) {v : ℕ} {i : Fin q} : letter q n e P d v = some i ↔ InCell n e P d v i := by
  unfold letter
  constructor
  · intro h
    split_ifs at h with h1
    rw [← Option.some.inj h]
    exact h1.choose_spec
  · intro h
    have h1 : ∃ i : Fin q, InCell n e P d v i := ⟨i, h⟩
    rw [dite_eq_left h1]
    exact congrArg some (Fin.ext (h1.choose_spec.unique he hd h))

theorem end_pos (h0 : e 0 = 0) (hn : 0 < n) (he : ∀ i < n, e i < e (i + 1)) : 0 < e n := by
  have h1 := he 0 hn
  have h2 := ends_mono he (show 0 + 1 ≤ n from hn) le_rfl
  linarith

theorem cellLaw_law (hq : n ≤ q) (h0 : e 0 = 0) (hn : 0 < n) (he : ∀ i < n, e i < e (i + 1)) :
    (∀ a, 0 ≤ cellLaw q n e a) ∧ ∑ a, cellLaw q n e a = 1 := by
  have hp := end_pos h0 hn he
  constructor
  · rintro (_ | i)
    · exact le_rfl
    · simp only [cellLaw]
      split_ifs with h
      · exact div_nonneg (by linarith [he i h]) hp.le
      · exact le_rfl
  · rw [Fintype.sum_option]
    simp only [cellLaw, zero_add]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then (e (i + 1) - e i) / e n else 0) q, ← Finset.sum_filter]
    have : (Finset.range q).filter (fun i => i < n) = Finset.range n := by ext i; simp; omega
    rw [this, ← Finset.sum_div, Finset.sum_range_sub, h0, sub_zero, div_self hp.ne']

/-- Frequency of the letter a below N. -/
def freq {A : Type} (N : ℕ) (κ : ℕ → A) (a : A) : ℝ := (((Finset.range N).filter fun v => κ v = a).card : ℝ) / N

theorem freq_law {A : Type} [Fintype A] {N : ℕ} (hN : 0 < N) (κ : ℕ → A) :
    (∀ a, 0 ≤ freq N κ a) ∧ ∑ a, freq N κ a = 1 := by
  refine ⟨fun a => by unfold freq; positivity, ?_⟩
  unfold freq
  rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
  have := Finset.card_eq_sum_card_fiberwise (f := κ) (s := Finset.range N) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Finset.card_range] at this
  exact_mod_cast this.symm

/-- Slots in an open interval. -/
theorem count_between {x y : ℝ} (hP : 0 < P) (hx : 0 ≤ x) {N : ℕ} (hN : y ≤ (N : ℝ) / P) :
    ((((Finset.range N).filter fun v : ℕ => x < (v : ℝ) / P ∧ (v : ℝ) / P < y).card : ℕ) : ℝ) ≤ max 0 ((y - x) * P + 1) ∧
      (y - x) * P - 1 ≤ ((((Finset.range N).filter fun v : ℕ => x < (v : ℝ) / P ∧ (v : ℝ) / P < y).card : ℕ) : ℝ) := by
  have e : (Finset.range N).filter (fun v : ℕ => x < (v : ℝ) / P ∧ (v : ℝ) / P < y) = Finset.Ico (⌊x * P⌋₊ + 1) ⌈y * P⌉₊ := by
    ext v
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.lt_ceil, Nat.succ_le_iff, Nat.floor_lt (by positivity), lt_div_iff₀ hP, div_lt_iff₀ hP]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have := (le_div_iff₀ hP).1 hN
    exact_mod_cast h.2.trans_le this
  rw [e, Nat.card_Ico]
  have h1 := Nat.lt_floor_add_one (x * P)
  have h2 := Nat.floor_le (show 0 ≤ x * P by positivity)
  have h3 := Nat.le_ceil (y * P)
  constructor
  · rcases le_total ⌈y * P⌉₊ (⌊x * P⌋₊ + 1) with h | h
    · rw [Nat.sub_eq_zero_of_le h]; simp
    · rw [Nat.cast_sub h]
      refine le_trans ?_ (le_max_right _ _)
      have h4 : 0 ≤ y * P := by
        by_contra hneg
        rw [Nat.ceil_eq_zero.2 (not_le.1 hneg).le] at h
        omega
      have h5 := Nat.ceil_lt_add_one h4
      push_cast
      linarith
  · have h6 : ((⌈y * P⌉₊ : ℕ) : ℝ) - ((⌊x * P⌋₊ + 1 : ℕ) : ℝ) ≤ ((⌈y * P⌉₊ - (⌊x * P⌋₊ + 1) : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : ⌈y * P⌉₊ ≤ (⌈y * P⌉₊ - (⌊x * P⌋₊ + 1)) + (⌊x * P⌋₊ + 1))
    push_cast at h6
    linarith

/-- The frequencies are near to the relative lengths. -/
theorem freq_near (hq : n ≤ q) (h0 : e 0 = 0) (hn : 0 < n) (he : ∀ i < n, e i < e (i + 1)) (hP : 0 < P) (hd : 0 < d) (hPd : 1 / P ≤ d)
    (hde : d ≤ e n / 2) {N : ℕ} (hN : |(N : ℝ) / P - e n| ≤ d) (a : Option (Fin q)) :
    |freq N (letter q n e P d) a - cellLaw q n e a| ≤ (q + 1) * (8 * d / e n) := by
  have hp := end_pos h0 hn he
  have hN' := abs_le.1 hN
  have hNP : 0 < (N : ℝ) / P := by linarith
  have hN0 : (0 : ℝ) < N := by by_contra h; exact absurd hNP (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hP.le))
  have main : ∀ i : Fin q, |freq N (letter q n e P d) (some i) - cellLaw q n e (some i)| ≤ 8 * d / e n := by
    intro i
    have hC : freq N (letter q n e P d) (some i) = (((Finset.range N).filter fun v => InCell n e P d v i).card : ℝ) / N := by
      unfold freq
      congr 3
      ext v
      simp only [Finset.mem_filter, letter_some he hd.le]
    rw [hC]
    simp only [cellLaw]
    split_ifs with hi
    swap
    · simp only [InCell, hi, false_and, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero]; positivity
    simp only [InCell, hi, true_and]
    have hi0 : 0 ≤ e i := h0 ▸ ends_mono he (Nat.zero_le _) hi.le
    have hin : e (i + 1) ≤ e n := ends_mono he (show i.val + 1 ≤ n from hi) le_rfl
    have hii := he i hi
    obtain ⟨c1, c2⟩ := count_between (x := e i + d) (y := e (i + 1) - d) hP (by positivity) (N := N) (by linarith)
    set C := (((Finset.range N).filter fun v : ℕ => e i + d < (v : ℝ) / P ∧ (v : ℝ) / P < e (i + 1) - d).card : ℝ)
    have hd1 : 1 ≤ d * P := by rwa [div_le_iff₀ hP] at hPd
    have c3 : C ≤ (e (i + 1) - e i) * P + d * P := by
      refine c1.trans (max_le (by nlinarith) (by nlinarith))
    have c4 : (e (i + 1) - e i) * P - 3 * (d * P) ≤ C := by nlinarith
    have n1 : (N : ℝ) ≤ (e n + d) * P := by have : (N : ℝ) / P ≤ e n + d := by linarith
                                            rwa [div_le_iff₀ hP] at this
    have n2 : (e n - d) * P ≤ N := by have : e n - d ≤ (N : ℝ) / P := by linarith
                                      rwa [le_div_iff₀ hP] at this
    have n3 : e n / 2 * P ≤ N := le_trans (by gcongr; linarith) n2
    set g := e (i + 1) - e i with hg
    have g1 : 0 < g := by linarith
    have g2 : g ≤ e n := by linarith
    rw [div_sub_div _ _ hN0.ne' hp.ne', abs_div, abs_of_pos (mul_pos hN0 hp), div_le_div_iff₀ (mul_pos hN0 hp) hp]
    have k1 : |C * e n - N * g| ≤ 4 * (d * P) * e n := by
      rw [abs_le]
      constructor <;> nlinarith [mul_pos (mul_pos hd hP) hp, mul_le_mul_of_nonneg_left g2 (mul_pos hd hP).le, mul_le_mul_of_nonneg_right c3 hp.le,
        mul_le_mul_of_nonneg_right c4 hp.le, mul_le_mul_of_nonneg_right n1 g1.le, mul_le_mul_of_nonneg_right n2 g1.le]
    have k2 : 4 * (d * P) * e n ≤ 8 * d * N := by nlinarith [mul_le_mul_of_nonneg_left n3 hd.le]
    calc _ ≤ 8 * d * N * e n := mul_le_mul_of_nonneg_right (k1.trans k2) hp.le
      _ = _ := by ring
  have hb : 0 ≤ 8 * d / e n := by positivity
  cases a with
  | some i => exact (main i).trans (by nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
  | none =>
    have s1 := (freq_law (Nat.cast_pos.1 hN0) (letter q n e P d)).2
    have s2 := (cellLaw_law hq h0 hn he).2
    rw [Fintype.sum_option] at s1 s2
    have : freq N (letter q n e P d) none - cellLaw q n e none =
        -∑ i : Fin q, (freq N (letter q n e P d) (some i) - cellLaw q n e (some i)) := by
      rw [Finset.sum_sub_distrib]; linarith
    rw [this, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => main i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith

end CriticalFK.P2022
