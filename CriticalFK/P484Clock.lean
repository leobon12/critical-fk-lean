import CriticalFK.S08DefsConvergence

/-! P484: a piecewise linear change of time through finitely many prescribed points. -/
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace CriticalFK.P484

/-- Keep `l` up to `p`, then go on with slope `c`. -/
def bend (l : ℝ≥0 ≃o ℝ≥0) (p c t : ℝ≥0) : ℝ≥0 := l (min t p) + c * (t - p)

theorem bend_le {l : ℝ≥0 ≃o ℝ≥0} {p c t : ℝ≥0} (h : t ≤ p) : bend l p c t = l t := by
  simp [bend, min_eq_left h, tsub_eq_zero_of_le h]

theorem bend_ge {l : ℝ≥0 ≃o ℝ≥0} {p c t : ℝ≥0} (h : p ≤ t) : bend l p c t = l p + c * (t - p) := by
  simp [bend, min_eq_right h]

theorem bend_strictMono (l : ℝ≥0 ≃o ℝ≥0) (p : ℝ≥0) {c : ℝ≥0} (hc : 0 < c) : StrictMono (bend l p c) := by
  intro s t h
  rcases le_total t p with h1 | h1
  · rw [bend_le h1, bend_le (h.le.trans h1)]; exact l.strictMono h
  · rw [bend_ge h1]
    rcases le_total s p with h2 | h2
    · rw [bend_le h2]
      rcases h2.lt_or_eq with h3 | rfl
      · exact (l.strictMono h3).trans_le le_self_add
      · exact lt_add_of_pos_right _ (mul_pos hc (tsub_pos_of_lt h))
    · rw [bend_ge h2]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (tsub_lt_tsub_right_of_le h2 h) hc) _

theorem bend_surjective (l : ℝ≥0 ≃o ℝ≥0) (p : ℝ≥0) {c : ℝ≥0} (hc : 0 < c) : Function.Surjective (bend l p c) := by
  intro y
  rcases le_total y (l p) with h | h
  · refine ⟨l.symm y, ?_⟩
    rw [bend_le ((l.symm_apply_le).2 h), l.apply_symm_apply]
  · refine ⟨p + (y - l p) / c, ?_⟩
    rw [bend_ge le_self_add, add_tsub_cancel_left, mul_div_cancel₀ _ hc.ne', add_tsub_cancel_of_le h]

/-- One more point: `l` is kept up to `p`, the new value at `q` is `w`, linear between. -/
theorem extend {l : ℝ≥0 ≃o ℝ≥0} {p q w : ℝ≥0} {ε : ℝ} (hq : p < q) (hw : l p < w)
    (h1 : |(l p : ℝ) - p| < ε) (h2 : |(w : ℝ) - q| < ε) :
    ∃ l' : ℝ≥0 ≃o ℝ≥0, (∀ t ≤ p, l' t = l t) ∧ l' q = w ∧ ∀ t, p ≤ t → t ≤ q → |(l' t : ℝ) - t| < ε := by
  have hqp : 0 < q - p := tsub_pos_of_lt hq
  set c : ℝ≥0 := (w - l p) / (q - p) with hc
  have hc0 : 0 < c := div_pos (tsub_pos_of_lt hw) hqp
  let l' := StrictMono.orderIsoOfSurjective _ (bend_strictMono l p hc0) (bend_surjective l p hc0)
  have hl (t) : l' t = bend l p c t := rfl
  refine ⟨l', fun t ht => bend_le ht, ?_, fun t h3 h4 => ?_⟩
  · rw [hl, bend_ge hq.le, hc, div_mul_cancel₀ _ hqp.ne', add_tsub_cancel_of_le hw.le]
  · rw [hl, bend_ge h3]
    have h5 : (0 : ℝ) < q - p := sub_pos.2 (by exact_mod_cast hq)
    have h6 : ((c : ℝ≥0) : ℝ) = (w - l p) / (q - p) := by
      rw [hc, NNReal.coe_div, NNReal.coe_sub hw.le, NNReal.coe_sub hq.le]
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub h3, h6]
    set r : ℝ := ((t : ℝ) - p) / (q - p) with hr
    have r0 : 0 ≤ r := div_nonneg (sub_nonneg.2 (by exact_mod_cast h3)) h5.le
    have r1 : r ≤ 1 := by
      rw [hr, div_le_one h5]
      have : (t : ℝ) ≤ q := by exact_mod_cast h4
      linarith
    have e1 : (t : ℝ) = p + r * (q - p) := by rw [hr]; field_simp; ring
    have e : ((l p : ℝ≥0) : ℝ) + (w - l p) / (q - p) * (t - p) - t =
        (1 - r) * (l p - p) + r * (w - q) := by
      have : ((w : ℝ) - l p) / (q - p) * (t - p) = r * (w - l p) := by rw [hr]; ring
      rw [this]; linear_combination -e1
    rw [e]
    obtain ⟨a1, a2⟩ := abs_lt.1 h1
    obtain ⟨b1, b2⟩ := abs_lt.1 h2
    rw [abs_lt]
    rcases r0.eq_or_lt with h0 | h0
    · rw [← h0]; constructor <;> linarith
    · constructor <;> nlinarith [sub_nonneg.2 r1]

/-- A change of time with prescribed values at finitely many points. -/
theorem exists_clock {s τ : ℕ → ℝ≥0} {ε : ℝ} (hε : 0 < ε) (hs0 : s 0 = 0) (h0 : τ 0 = 0) (hs : StrictMono s) (M : ℕ)
    (hτ : ∀ i < M, τ i < τ (i + 1)) (hc : ∀ i ≤ M, |(s i : ℝ) - τ i| < ε) :
    ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ i ≤ M, l (τ i) = s i) ∧ ∀ t ≤ τ M, |(l t : ℝ) - t| < ε := by
  induction M with
  | zero =>
    refine ⟨OrderIso.refl _, fun i hi => ?_, fun t _ => by simpa using hε⟩
    obtain rfl := Nat.le_zero.1 hi
    simp [hs0, h0]
  | succ M ih =>
    obtain ⟨l, h1, h2⟩ := ih (fun i hi => hτ i (by omega)) fun i hi => hc i (by omega)
    have hmono : ∀ i ≤ M, τ i ≤ τ M := by
      intro i hi
      induction hi using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ k hk ih' => exact (hτ k (by omega)).le.trans ih'
    obtain ⟨l', h3, h4, h5⟩ := extend (l := l) (hτ M (by omega)) (w := s (M + 1))
      (by rw [h1 M le_rfl]; exact hs (Nat.lt_succ_self M)) (h2 _ le_rfl) (hc _ le_rfl)
    refine ⟨l', fun i hi => ?_, fun t ht => ?_⟩
    · rcases Nat.le_succ_iff.1 hi with h | rfl
      · rw [h3 _ (hmono i h), h1 i h]
      · exact h4
    · rcases le_total t (τ M) with h | h
      · rw [h3 _ h]; exact h2 t h
      · exact h5 t h ht

end CriticalFK.P484
