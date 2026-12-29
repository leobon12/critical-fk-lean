import CriticalFK.F10RecordUniform
import CriticalFK.F10RecordProduct
import CriticalFK.F10SeparatedDepths

/-! Lemma 11.6 for any finite number of separated depths. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

theorem descending_records_bound (lambda : ℝ) (hlambda : 0 < lambda)
    (hlambda_half : lambda < 1 / 2) :
    ∃ C W : ℝ, 0 < C ∧ 1 ≤ W ∧ ∀ (m : ℕ) (x w : Fin m → ℝ),
      (∀ i, W ≤ w i) → SeparatedDepths x w →
      recordsMass x w ≤ ∏ i,
        ENNReal.ofReal (C * (w i / depthGap x i) ^ lambda) := by
  obtain ⟨C, W, hC, hW, hbound⟩ :=
    descending_record_bound_positive_center lambda hlambda hlambda_half
  refine ⟨C * 2 ^ lambda, W, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _), hW, ?_⟩
  intro m x w hw hs
  have hwpos : ∀ i, 0 < w i := fun i => by have := hw i; linarith
  have hdpos : ∀ i, 0 < depthGap x i := fun i => by
    have := hs.1 i
    have := hwpos i
    linarith
  apply iSup_le
  intro n
  calc
    _ ≤ wordMass rawWeight n (fun v => weakRecordsIn v (fun i => x i + 0) w) :=
      wordMass_mono _ _ _ _ (fun v hv i => by simpa using recordIn_weak (hv i))
    _ ≤ _ := by
      apply weakRecords_product_bound rawWeight rawWeight_sum m x w
        (fun i => ENNReal.ofReal ((C * 2 ^ lambda) * (w i / depthGap x i) ^ lambda))
        (fun i => (hwpos i).le) (separatedDepths_disjoint hwpos hs)
      · intro i j hij p hlo hhi k
        have hd := depthGap_adjacent x i j hij
        obtain ⟨hprev, hnext⟩ := separatedDepths_adjacent hs i j hij
        have hwi := hwpos i
        have hwj := hwpos j
        apply weakRecord_bound_shift hlambda.le hC.le hbound (hw j) hwj.le
          (d := depthGap x j) (by linarith) (hdpos j)
        rw [hd]
        linarith
      · intro i hi k
        have hd := depthGap_zero x i hi
        have hx := hs.1 i
        rw [hd] at hx
        have hwi := hwpos i
        apply weakRecord_bound_shift hlambda.le hC.le hbound (hw i) hwi.le
          (d := depthGap x i) (by linarith) (hdpos i)
        rw [hd]
        linarith

#print axioms descending_records_bound
end CriticalFK.F10
