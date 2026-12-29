import CriticalFK.P162CauchyBounds
import CriticalFK.P162ResidualMoments

/-! Finite signed bins, with the central and exterior regions assigned label zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162

instance binLabel_singletons (N : ℕ) : MeasurableSingletonClass (Option (Bool × Fin N)) := by
  constructor
  intro c
  cases c with
  | none => exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  | some c =>
    have H : MeasurableSet (some '' ({c} : Set (Bool × Fin N))) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨{c}, measurableSet_singleton c, rfl⟩)
    simpa using H

def orient (s : Bool) (x : ℝ) : ℝ := if s then x else -x

lemma orient_abs (s : Bool) (x : ℝ) : |orient s x| = |x| := by cases s <;> simp [orient]
lemma orient_orient (s : Bool) (x : ℝ) : orient s (orient s x) = x := by cases s <;> simp [orient]
lemma measurable_orient (s : Bool) : Measurable (orient s) := by cases s; exact measurable_id.neg; exact measurable_id

def binHit (a : ℝ) {N : ℕ} (c : Bool × Fin N) (x : ℝ) : Prop :=
  a * (c.2.val + 1) < orient c.1 x ∧ orient c.1 x ≤ a * (c.2.val + 2)

lemma binHit_unique {a : ℝ} (ha : 0 < a) {N : ℕ} {c d : Bool × Fin N} {x : ℝ}
    (hc : binHit a c x) (hd : binHit a d x) : c = d := by
  have hcx : 0 < orient c.1 x := lt_trans (by positivity) hc.1
  have hdx : 0 < orient d.1 x := lt_trans (by positivity) hd.1
  have hs : c.1 = d.1 := by
    rcases c with ⟨s,i⟩; rcases d with ⟨t,j⟩
    cases s <;> cases t <;> simp_all [orient] <;> linarith
  dsimp [binHit] at hc hd
  have hi : c.2.val = d.2.val := by
    rcases lt_trichotomy c.2.val d.2.val with h | h | h
    · have H : (c.2.val : ℝ) + 2 ≤ d.2.val + 1 := by exact_mod_cast (show c.2.val + 2 ≤ d.2.val + 1 by omega)
      have H' := mul_le_mul_of_nonneg_left H ha.le
      rw [hs] at hc
      linarith [hc.2, hd.1]
    · exact h
    · have H : (d.2.val : ℝ) + 2 ≤ c.2.val + 1 := by exact_mod_cast (show d.2.val + 2 ≤ c.2.val + 1 by omega)
      have H' := mul_le_mul_of_nonneg_left H ha.le
      rw [hs] at hc
      linarith [hd.2, hc.1]
  exact Prod.ext hs (Fin.ext hi)

lemma bin_intervals {a : ℝ} (ha : 0 < a) (N : ℕ) (u : ℝ) :
    (∃ j : Fin N, a * (j.val + 1) < u ∧ u ≤ a * (j.val + 2)) ↔
      a < u ∧ u ≤ a * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    constructor
    · rintro ⟨j, hl, hu⟩
      have hj : (j.val : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
      constructor
      · have : a ≤ a * (j.val + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
        exact this.trans_lt hl
      · push_cast; nlinarith
    · rintro ⟨hl, hu⟩
      by_cases h : u ≤ a * (N + 1)
      · obtain ⟨j, hj⟩ := ih.mpr ⟨hl, h⟩
        exact ⟨j.castSucc, hj⟩
      · refine ⟨Fin.last N, ?_, ?_⟩
        · simpa using lt_of_not_ge h
        · push_cast at hu ⊢; linarith

lemma exists_binHit {a : ℝ} (ha : 0 < a) (N : ℕ) (x : ℝ) :
    (∃ c : Bool × Fin N, binHit a c x) ↔ a < |x| ∧ |x| ≤ a * (N + 1) := by
  constructor
  · rintro ⟨⟨s,j⟩, hj⟩
    have H := (bin_intervals ha N (orient s x)).mp ⟨j,hj⟩
    have he : orient s x = |x| := by
      rw [← orient_abs s x, abs_of_pos (ha.trans H.1)]
    rwa [he] at H
  · intro H
    obtain ⟨j,hj⟩ := (bin_intervals ha N |x|).mpr H
    by_cases hx : 0 ≤ x
    · exact ⟨(true,j), by simpa [binHit, orient, abs_of_nonneg hx] using hj⟩
    · exact ⟨(false,j), by simpa [binHit, orient, abs_of_neg (lt_of_not_ge hx)] using hj⟩

def binLabel (a : ℝ) (N : ℕ) (x : ℝ) : Option (Bool × Fin N) :=
  if h : ∃ c : Bool × Fin N, binHit a c x then some h.choose else none

lemma binLabel_eq_some {a : ℝ} (ha : 0 < a) {N : ℕ} {x : ℝ} {c : Bool × Fin N} :
    binLabel a N x = some c ↔ binHit a c x := by
  unfold binLabel
  split_ifs with h
  · constructor
    · intro H; cases Option.some.inj H; exact h.choose_spec
    · intro H; exact congrArg some (binHit_unique ha h.choose_spec H)
  · simp only [reduceCtorEq, false_iff]
    exact fun H => h ⟨c,H⟩

lemma binLabel_eq_none {a : ℝ} (ha : 0 < a) {N : ℕ} {x : ℝ} :
    binLabel a N x = none ↔ ¬ (a < |x| ∧ |x| ≤ a * (N + 1)) := by
  unfold binLabel
  simp only [dite_eq_right_iff, Option.some_ne_none, imp_false]
  exact not_congr (exists_binHit ha N x)

lemma measurable_binLabel {a : ℝ} (ha : 0 < a) (N : ℕ) : Measurable (binLabel a N) := by
  apply measurable_to_countable'
  intro c
  cases c with
  | none =>
    change MeasurableSet {x | binLabel a N x = none}
    simp only [binLabel_eq_none ha]
    exact ((measurableSet_lt measurable_const (measurable_id.abs : Measurable (fun x : ℝ => |x|))).inter
      (measurableSet_le measurable_id.abs measurable_const)).compl
  | some c =>
    change MeasurableSet {x | binLabel a N x = some c}
    simp only [binLabel_eq_some ha, binHit]
    exact (measurableSet_lt measurable_const (measurable_orient c.1)).inter
      (measurableSet_le (measurable_orient c.1) measurable_const)

def binValue (a : ℝ) {N : ℕ} : Option (Bool × Fin N) → ℝ
  | none => 0
  | some c => orient c.1 (a * (c.2.val + 1))

lemma binValue_abs {a : ℝ} (ha : 0 < a) {N : ℕ} (c : Option (Bool × Fin N)) :
    |binValue a c| ≤ a * (N + 1) := by
  cases c with
  | none => simp [binValue]; positivity
  | some c =>
    rw [binValue, orient_abs, abs_of_nonneg (by positivity)]
    have hj : (c.2.val : ℝ) ≤ N := by exact_mod_cast c.2.isLt.le
    nlinarith

lemma bin_residual_bounds {a : ℝ} (ha : 0 < a) (N : ℕ) (x : ℝ) :
    |truncatedReal (a * (N + 1)) x - binValue a (binLabel a N x)| ≤ a ∧
    |truncatedReal (a * (N + 1)) x - binValue a (binLabel a N x)| ≤ |x| := by
  generalize he : binLabel a N x = c
  cases c with
  | none =>
    have hn := (binLabel_eq_none ha).mp he
    simp only [binValue, sub_zero, truncatedReal]
    split_ifs with hx
    · exact ⟨le_of_not_gt (fun H => hn ⟨H,hx⟩), le_rfl⟩
    · simp only [abs_zero]; exact ⟨ha.le, abs_nonneg x⟩
  | some c =>
    have hc := (binLabel_eq_some ha).mp he
    have hx := (exists_binHit ha N x).mp ⟨c,hc⟩
    rw [truncatedReal, if_pos hx.2, binValue]
    rcases c with ⟨s,j⟩
    have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    cases s <;> simp only [binHit, orient, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    · rw [sub_neg_eq_add, abs_of_neg (by nlinarith : x + a * (j.val + 1) < 0), abs_of_neg (by nlinarith : x < 0)]
      constructor <;> nlinarith
    · rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (by nlinarith : 0 < x)]
      constructor <;> nlinarith

lemma bin_residual_sq {a : ℝ} (ha : 0 < a) (N : ℕ) (x : ℝ) :
    (truncatedReal (a * (N + 1)) x - binValue a (binLabel a N x)) ^ 2 ≤
      a ^ 2 * cappedSquare a x := by
  obtain ⟨h1,h2⟩ := bin_residual_bounds ha N x
  unfold cappedSquare
  rw [mul_min_of_nonneg _ _ (sq_nonneg a), div_pow,
    mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne'), mul_one, le_min_iff]
  constructor
  · exact sq_le_sq.mpr h2
  · simpa using (sq_le_sq₀ (abs_nonneg _) ha.le).mpr h1

end CriticalFK.P162
