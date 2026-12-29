import CriticalFK.F14StoppedWeights
import CriticalFK.F14Volume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CriticalFK.F14
open scoped ENNReal

theorem criticalX_pos : 0 < criticalX := by unfold criticalX; positivity

theorem criticalC_pos : 0 < criticalC := by
  unfold criticalC
  exact one_div_pos.mpr (mul_pos (by norm_num) criticalX_pos)

theorem critical_scale : criticalC⁻¹ * (1 / 2 : ℝ) = criticalX := by
  simp only [criticalC, one_div, inv_inv]
  ring

theorem step_perimeter_exposure {s : ℕ} {a : Step} (ha : a.Valid s) :
    2 + a.child + a.next s = s + a.exposure := by
  cases a with
  | bridge side j =>
    simp only [Step.Valid, Step.child, Step.next, Step.exposure] at *
    omega
  | face side runs =>
    simp only [Step.Valid, Step.child, Step.next, Step.exposure] at *
    omega

theorem markedRawWeight_exposure {s : ℕ} {a : Step} (ha : a.Valid s) :
    markedRawWeight a = criticalC⁻¹ ^ 2 * (1 / 2 : ℝ) ^ a.exposure *
      criticalF a.child := by
  cases a with
  | bridge side j => simp [markedRawWeight, Step.exposure, Step.child]
  | face side runs => simp [markedRawWeight, Step.exposure, Step.child, ha.1]

noncomputable def realWordPartition (s : ℕ) (w : Word) : ℝ :=
  criticalX ^ wordExposure w *
    ((children s w).map (fun q => (partition q).toReal)).prod / (partition s).toReal

theorem partition_toReal_pos (hf : ∀ q, partition q < ⊤) (p : ℕ) :
    0 < (partition p).toReal :=
  ENNReal.toReal_pos (ne_of_gt (partition_positive p)) (ne_of_lt (hf p))

theorem criticalF_pos (hf : ∀ q, partition q < ⊤) (p : ℕ) : 0 < criticalF p := by
  unfold criticalF
  exact mul_pos (pow_pos (inv_pos.mpr criticalC_pos) _) (partition_toReal_pos hf p)

theorem likelihood_step (s : ℕ) (a : Step) (ha : a.Valid s) :
    markedRawWeight a * (criticalF (a.next s) / criticalF s) =
      criticalX ^ a.exposure * (partition a.child).toReal *
        (partition (a.next s)).toReal / (partition s).toReal := by
  rw [markedRawWeight_exposure ha]
  simp only [criticalF]
  have hu : criticalC⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt criticalC_pos)
  have he : criticalC⁻¹ ^ 2 * criticalC⁻¹ ^ a.child * criticalC⁻¹ ^ a.next s =
      criticalC⁻¹ ^ s * criticalC⁻¹ ^ a.exposure := by
    rw [← pow_add, ← pow_add, step_perimeter_exposure ha, pow_add]
  calc
    _ = ((criticalC⁻¹ ^ 2 * criticalC⁻¹ ^ a.child * criticalC⁻¹ ^ a.next s) *
        (1 / 2 : ℝ) ^ a.exposure * (partition a.child).toReal *
        (partition (a.next s)).toReal) /
        (criticalC⁻¹ ^ s * (partition s).toReal) := by ring
    _ = _ := by
      rw [he]
      simp only [mul_assoc]
      rw [mul_div_mul_left _ _ (pow_ne_zero s hu)]
      rw [← mul_assoc, ← mul_pow, critical_scale]

theorem realWordPartition_nil (hf : ∀ q, partition q < ⊤) (s : ℕ) :
    realWordPartition s [] = 1 := by
  simp [realWordPartition, wordExposure, children,
    ne_of_gt (partition_toReal_pos hf s)]

theorem realWordPartition_cons (hf : ∀ q, partition q < ⊤)
    (s : ℕ) (a : Step) (w : Word) :
    realWordPartition s (a :: w) =
      (criticalX ^ a.exposure * (partition a.child).toReal *
        (partition (a.next s)).toReal / (partition s).toReal) *
      realWordPartition (a.next s) w := by
  simp only [realWordPartition, wordExposure, List.map_cons, List.sum_cons,
    List.prod_cons, children, pow_add]
  field_simp [ne_of_gt (partition_toReal_pos hf s),
    ne_of_gt (partition_toReal_pos hf (a.next s))]

theorem realWordPartition_likelihood (hf : ∀ q, partition q < ⊤)
    (s : ℕ) (w : Word) (hw : ValidWord s w) :
    realWordPartition s w = transformedWeight markedRawWeight criticalF s w := by
  induction w generalizing s with
  | nil => exact realWordPartition_nil hf s
  | cons a w ih =>
    rw [realWordPartition_cons hf, ← likelihood_step s a hw.1,
      ih (a.next s) hw.2]
    rfl

theorem partitionProduct_toReal (qs : List ℕ) :
    ((qs.map partition).prod).toReal =
      (qs.map (fun q => (partition q).toReal)).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih => simp [ENNReal.toReal_mul, ih]

theorem segmentWordMass_real (p : ℕ) (hp : 0 < p) (w : Word)
    (hw : IsSegmentFrom p (segmentBudget p) p w) :
    segmentWordMass p w = ENNReal.ofReal (realWordPartition p w) := by
  have hfin : segmentWordMass p w ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (segmentWordMass_le_one p w)
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  rw [segmentWordMass_formula p hp w hw, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal criticalX_pos.le, partitionProduct_toReal]
  unfold realWordPartition
  ring

theorem segmentBudget_pos (p : ℕ) : 0 < segmentBudget p := by
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem stopped_word_likelihood (hf : ∀ q, partition q < ⊤)
    (p : ℕ) (hp : 0 < p) (w : Word)
    (hw : IsSegmentFrom p (segmentBudget p) p w) :
    segmentWordMass p w = ENNReal.ofReal
      (rawWeight markedRawWeight w * (criticalF (endPerimeter p w) / criticalF p)) := by
  rw [segmentWordMass_real p hp w hw,
    realWordPartition_likelihood hf p w (segment_valid ⟨hp, segmentBudget_pos p, hw⟩),
    weight_telescopes markedRawWeight criticalF (fun s => ne_of_gt (criticalF_pos hf s))]

theorem markedRawWeight_nonneg (a : Step) : 0 ≤ markedRawWeight a := by
  have hc := criticalC_pos
  cases a with
  | bridge side j => simp only [markedRawWeight, criticalF]; positivity
  | face side runs =>
    simp only [markedRawWeight]
    split_ifs
    · unfold criticalF; positivity
    · rfl

theorem stopped_word_bound_of_ratio (hf : ∀ q, partition q < ⊤)
    (p : ℕ) (hp : 0 < p) (w : Word) (C : ℝ)
    (hc : ∀ q, p ≤ 8 * q → criticalF q / criticalF p ≤ C) (hp8 : 8 ≤ p) :
    segmentWordMass p w ≤ ENNReal.ofReal (C * rawWeight markedRawWeight w) := by
  by_cases hw : IsSegmentFrom p (segmentBudget p) p w
  · have hs : IsSegment p (segmentBudget p) w := ⟨hp, segmentBudget_pos p, hw⟩
    rw [segmentWordMass_real p hp w hw,
      realWordPartition_likelihood hf p w (segment_valid hs)]
    apply ENNReal.ofReal_le_ofReal
    exact word_domination markedRawWeight criticalF
      (fun s => ne_of_gt (criticalF_pos hf s)) markedRawWeight_nonneg p w C
      (hc _ (segment_endpoint_lower hp8 hs))
  · rw [segmentWordMass_invalid p hp w hw]
    exact bot_le

end CriticalFK.F14
