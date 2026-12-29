import CriticalFK.P163ConditionalMarks
import CriticalFK.P163SequenceLaws

/-! Conditional mark bounds as statements about the exact finite measures. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

lemma peelWord_event (b : SideLengths) (n : ℕ) (A : List Step → Prop) :
    peelWordLaw b n {w | A (List.ofFn w)} =
      ∑' w : List Step, if w.length = n ∧ A w then peelWordMass b w else 0 := by
  have := countable_step
  have hA : MeasurableSet {w : Fin n → Step | A (List.ofFn w)} := .of_discrete
  rw [peelWordLaw, Measure.sum_apply _ hA]
  have hsupp : Function.support (fun w : List Step =>
      if w.length = n ∧ A w then peelWordMass b w else 0) ⊆
      range (List.ofFn : (Fin n → Step) → List Step) := by
    intro w hw
    have hn : w.length = n := by
      by_contra hn
      exact hw (by simp [hn])
    subst n
    exact ⟨w.get, List.ofFn_get w⟩
  rw [← List.ofFn_injective.tsum_eq hsupp]
  refine tsum_congr fun w => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases ha : A (List.ofFn w) <;> simp [ha]

theorem peelWord_ring_bound (h : S08.L5_10d) (b : SideLengths) (n i : ℕ)
    (A : List RawMove → Prop) (I : ℕ → Prop) (B : ℕ → Set (List ℕ)) {η : ℝ≥0∞}
    (hI : ∀ k, I k → 0 < k) (hB : ∀ k, I k → ringLaw S03.f k (B k) ≤ η) :
    peelWordLaw b n {w | A ((List.ofFn w).map forgetStep) ∧ wordTest I B i (List.ofFn w)} ≤
      η * peelWordLaw b n {w | A ((List.ofFn w).map forgetStep) ∧
        wordTest I (fun _ => univ) i (List.ofFn w)} := by
  rw [peelWord_event b n (fun w => A (w.map forgetStep) ∧ wordTest I B i w),
    peelWord_event b n (fun w => A (w.map forgetStep) ∧ wordTest I (fun _ => univ) i w)]
  have hh := word_ring_bound h b
    (fun r => if r.length = n ∧ A r then 1 else 0) I B hI hB i []
  convert hh using 1
  · apply tsum_congr
    intro w
    by_cases hn : w.length = n <;> by_cases ha : A (w.map forgetStep) <;>
      by_cases hw : wordTest I B i w <;> simp [hn, ha, hw]
  · congr 1
    apply tsum_congr
    intro w
    by_cases hn : w.length = n <;> by_cases ha : A (w.map forgetStep) <;>
      by_cases hw : wordTest I (fun _ => univ) i w <;> simp [hn, ha, hw]

lemma wordTest_ofFn {n : ℕ} (I : ℕ → Prop) (B : ℕ → Set (List ℕ))
    (i : Fin n) (w : Fin n → Step) : wordTest I B i (List.ofFn w) = faceTest I B (w i) := by
  simp [wordTest, i.isLt]

#print axioms peelWord_ring_bound
end CriticalFK.P163
