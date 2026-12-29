import CriticalFK.F10WeakRecords

/-! The finite strong-Markov product bound for separated record bands. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

/-- Uniform transition estimates between adjacent bands multiply without a
factor depending on the time horizon or on the number of targets. -/
theorem weakRecords_product_bound (q : ℤ → ℝ≥0∞) (hq : (∑' z, q z) = 1)
    (m : ℕ) (x w : Fin m → ℝ) (b : Fin m → ℝ≥0∞)
    (hw : ∀ i, 0 ≤ w i)
    (hsep : ∀ i j, i < j → x i + w i < x j - w j)
    (htrans : ∀ i j, j.val = i.val + 1 → ∀ p : ℝ,
      -x i - w i ≤ p → p ≤ -x i + w i → ∀ n : ℕ,
      wordMass q n (fun v => weakRecordIn v (x j + p) (w j)) ≤ b j)
    (p : ℝ)
    (hinit : ∀ i, i.val = 0 → ∀ n : ℕ,
      wordMass q n (fun v => weakRecordIn v (x i + p) (w i)) ≤ b i)
    (n : ℕ) :
    wordMass q n (fun v => weakRecordsIn v (fun i => x i + p) w) ≤ ∏ i, b i := by
  classical
  induction m generalizing p n with
  | zero => simpa using wordMass_le_one q hq n (fun v => weakRecordsIn v (fun i => x i + p) w)
  | succ m ih =>
    have htail : ∀ k p', -x 0 - w 0 ≤ p' → p' ≤ -x 0 + w 0 →
        wordMass q k (fun v => weakRecordsIn v (fun i : Fin m => x i.succ + p')
          (fun i => w i.succ)) ≤ ∏ i : Fin m, b i.succ := by
      intro k p' hlo hhi
      apply ih (fun i => x i.succ) (fun i => w i.succ) (fun i => b i.succ)
        (fun i => hw i.succ)
        (fun i j hij => hsep i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
        (fun i j hij => htrans i.succ j.succ (by simpa using hij)) p'
      intro i hi k'
      exact htrans 0 i.succ (by simp [hi]) p' hlo hhi k'
    have hstop := wordMass_stopped_continuation q hq (x 0) (w 0)
      (∏ i : Fin m, b i.succ)
      (fun k p' v => weakRecordsIn v (fun i => x i + p') w)
      (fun k p' v hv => hv 0)
      (by
        intro k p' z v hp hv i
        have hix : w i < x i + p' := by
          by_cases hi : i = 0
          · simpa [hi] using hp
          · have hi0 : (0 : Fin (m + 1)) < i := Fin.pos_iff_ne_zero.mpr hi
            have hs := hsep 0 i hi0
            have hw0 := hw 0
            linarith
        have hh := weakRecordIn_cons_imp z v hix (hv i)
        simpa only [add_assoc] using hh)
      (by
        intro k p' hp hpos
        calc
          _ ≤ wordMass q k (fun v => weakRecordsIn v (fun i : Fin m => x i.succ + p')
              (fun i => w i.succ)) := wordMass_mono q k _ _ (fun v hv i => hv i.succ)
          _ ≤ _ := htail k p' (by linarith) (by linarith)) n p
    rw [Fin.prod_univ_succ]
    exact hstop.trans (by
      rw [mul_comm (b 0)]
      exact mul_le_mul' le_rfl (hinit 0 rfl n))

end CriticalFK.F10
