import CriticalFK.S19StatementsAnalytic2
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Exact conversion between stopped-word tests and expected child counts. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CriticalFK.P385
open F14

lemma stepAtom_ne_top (p : ℕ) (a : Step) : S19.stepAtom p a ≠ ⊤ := by
  unfold S19.stepAtom
  split_ifs <;> finiteness

lemma stoppedAtom_ne_top (p t s : ℕ) (w : Word) : S19.stoppedAtom p t s w ≠ ⊤ := by
  induction t generalizing s w with
  | zero => simp only [S19.stoppedAtom]; split_ifs <;> finiteness
  | succ t ih =>
    by_cases hs : s = 0 ∨ ¬ InBand p s
    · simp only [S19.stoppedAtom, if_pos hs]; split_ifs <;> finiteness
    · cases w with
      | nil => simp [S19.stoppedAtom, hs]
      | cons a w =>
        simp only [S19.stoppedAtom, if_neg hs]
        exact ENNReal.mul_ne_top (stepAtom_ne_top s a) (ih (a.next s) w)

lemma wordMass_ne_top (p : ℕ) (w : Word) : S19.wordMass p w ≠ ⊤ :=
  stoppedAtom_ne_top p (segmentBudget p) p w

lemma meanChildren_toReal (p q : ℕ) :
    (S19.meanChildren p q).toReal =
      ∑' w : Word, (S19.wordMass p w).toReal * ((children p w).count q : ℝ) := by
  unfold S19.meanChildren
  rw [ENNReal.tsum_toReal_eq (fun w => ENNReal.mul_ne_top (wordMass_ne_top p w) (by finiteness))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]

lemma list_count_hasSum (l : List ℕ) (f : ℕ → ℝ) :
    HasSum (fun q => (l.count q : ℝ) * f q) (l.map f).sum := by
  induction l with
  | nil => simpa using (hasSum_zero (β := ℕ) (α := ℝ))
  | cons a l ih =>
    have h := (hasSum_ite_eq a (f a)).add ih
    convert h using 1
    · funext q
      by_cases hq : q = a
      · subst q
        simp [List.count_cons, Nat.cast_add]
        ring
      · simp [List.count_cons, hq, Ne.symm hq]
    · simp

lemma count_test_norm (p : ℕ) (w : Word) (f : ℕ → ℝ) (q : ℕ) :
    ‖(S19.wordMass p w).toReal * ((children p w).count q : ℝ) * f q‖ =
      (S19.wordMass p w).toReal * ((children p w).count q : ℝ) * |f q| := by
  simp [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

lemma child_test_product_summable (p : ℕ) (f : ℕ → ℝ)
    (hs : Summable (fun w : Word => (S19.wordMass p w).toReal *
      ((children p w).map (fun q => |f q|)).sum)) :
    Summable (fun wq : Word × ℕ => (S19.wordMass p wq.1).toReal *
      ((children p wq.1).count wq.2 : ℝ) * f wq.2) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  have hr (w : Word) : HasSum (fun q =>
      ‖(S19.wordMass p w).toReal * ((children p w).count q : ℝ) * f q‖)
      ((S19.wordMass p w).toReal * ((children p w).map (fun q => |f q|)).sum) := by
    convert (list_count_hasSum (children p w) (fun q => |f q|)).mul_left
      (S19.wordMass p w).toReal using 1 <;> first
    | rfl
    | (funext q; rw [count_test_norm]; ring)
  refine ⟨fun w => (hr w).summable, ?_⟩
  simpa only [(hr _).tsum_eq] using hs

/-- Absolute word-test summability is precisely what permits the countable
interchange. No disk-code/map identification enters this identity. -/
theorem meanChildren_test (p : ℕ) (f : ℕ → ℝ)
    (hs : Summable (fun w : Word => (S19.wordMass p w).toReal *
      ((children p w).map (fun q => |f q|)).sum)) :
    Summable (fun q => (S19.meanChildren p q).toReal * f q) ∧
    (∑' q, (S19.meanChildren p q).toReal * f q) =
      ∑' w : Word, (S19.wordMass p w).toReal * ((children p w).map f).sum := by
  have ht := child_test_product_summable p f hs
  have he (q : ℕ) : (S19.meanChildren p q).toReal * f q =
      ∑' w : Word, (S19.wordMass p w).toReal * ((children p w).count q : ℝ) * f q := by
    rw [meanChildren_toReal, tsum_mul_right]
  constructor
  · simp_rw [he]
    convert ht.prod_symm.prod using 1 <;> rfl
  · simp_rw [he]
    rw [ht.tsum_comm]
    apply tsum_congr
    intro w
    have hh := (list_count_hasSum (children p w) f).mul_left (S19.wordMass p w).toReal
    convert hh.tsum_eq using 1
    apply tsum_congr
    intro q
    ring

lemma meanChildren_ne_top_of_test (p : ℕ) (f : ℕ → ℝ)
    (hs : Summable (fun w : Word => (S19.wordMass p w).toReal *
      ((children p w).map (fun q => |f q|)).sum)) {q : ℕ} (hq : f q ≠ 0) :
    S19.meanChildren p q ≠ ⊤ := by
  have ht := (child_test_product_summable p f hs).prod_symm.prod_factor q
  have hsum : Summable (fun w : Word =>
      (S19.wordMass p w).toReal * ((children p w).count q : ℝ)) := by
    convert ht.mul_right (f q)⁻¹ using 1 <;> first
    | rfl
    | (funext w; simp only [Prod.fst_swap, Prod.snd_swap, mul_assoc,
        mul_inv_cancel₀ hq, mul_one])
  have he : S19.meanChildren p q = ENNReal.ofReal
      (∑' w : Word, (S19.wordMass p w).toReal * ((children p w).count q : ℝ)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    unfold S19.meanChildren
    apply tsum_congr
    intro w
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (wordMass_ne_top p w)]
    simp
  rw [he]
  exact ENNReal.ofReal_ne_top

lemma K_toReal (p : ℕ) (hp : 0 < p) (q : ℕ+) :
    (S19.K p q).toReal = (S19.meanChildren p q).toReal * (S19.V q / S19.V p) := by
  simp [S19.K, hp, q.pos, ENNReal.toReal_mul, ENNReal.toReal_div, S19.V, mul_comm]

end CriticalFK.P385
