import CriticalFK.P161RingLaw
import CriticalFK.P161PeelWord
import CriticalFK.S08StatementsCauchy

/-! Conditional run weights at a fixed face. No positivity of disk
partition functions, or cancellation of intermediate disk weights, is used. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

lemma f_nonnegative (p : ℕ) : 0 ≤ S03.f p := by
  unfold S03.f S03.F
  exact mul_nonneg (zpow_nonneg P75.cStar_pos.le _) ENNReal.toReal_nonneg

lemma marked_nonnegative (s : Step) : 0 ≤ markedWeight s := by
  cases s with
  | bridge a j => exact mul_nonneg (sq_nonneg _) (f_nonnegative j)
  | face a r =>
    simp only [markedWeight]
    split_ifs
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (f_nonnegative _)
    · exact le_rfl

lemma word_face_factor (b : SideLengths) (u v : List Step) (a : Side)
    {k : ℕ} (hk : 0 < k) :
    ∃ A : ℝ≥0∞, ∀ r : List ℕ, r.length = k →
      peelWordMass b (u ++ .face a r :: v) = A * ringMass S03.f k r := by
  induction u generalizing b with
  | nil =>
    let s : Step := .face a (List.replicate k 0)
    cases he : lengthStep b s with
    | none =>
      refine ⟨0, fun r hr => ?_⟩
      have he' : lengthStep b (.face a r) = none := by
        simpa only [s, lengthStep, List.length_replicate, hr] using he
      simp [peelWordMass, he']
    | some c =>
      refine ⟨ENNReal.ofReal (S03.cStar⁻¹ ^ 2 *
        (S03.f c.perimeter / S03.f b.perimeter)) * peelWordMass c v, fun r hr => ?_⟩
      have he' : lengthStep b (.face a r) = some c := by
        simpa only [s, lengthStep, List.length_replicate, hr] using he
      simp only [List.nil_append, peelWordMass, he', peelStepMass, markedWeight,
        hr, hk, ite_true, ringMass]
      have hA : 0 ≤ S03.cStar⁻¹ ^ 2 * (S03.f c.perimeter / S03.f b.perimeter) :=
        mul_nonneg (sq_nonneg _) (div_nonneg (f_nonnegative _) (f_nonnegative _))
      rw [show S03.cStar⁻¹ ^ 2 * (1 / 2 : ℝ) ^ (k + r.sum) * S03.f r.sum *
          S03.f c.perimeter / S03.f b.perimeter =
          (S03.cStar⁻¹ ^ 2 * (S03.f c.perimeter / S03.f b.perimeter)) *
            ((1 / 2 : ℝ) ^ (k + r.sum) * S03.f r.sum) by ring,
        ENNReal.ofReal_mul hA]
      ring
  | cons s u ih =>
    cases he : lengthStep b s with
    | none => exact ⟨0, fun r _ => by simp [peelWordMass, he]⟩
    | some c =>
      obtain ⟨A, hA⟩ := ih c
      exact ⟨peelStepMass b s * A, fun r hr => by
        simp only [List.cons_append, peelWordMass, he, hA r hr, mul_assoc]⟩

lemma tsum_by_length (H : List ℕ → ℝ≥0∞) :
    (∑' k : ℕ, ∑' r : List ℕ, if r.length = k then H r else 0) = ∑' r, H r := by
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [tsum_eq_single r.length]
  · simp
  · intro k hk; simp [Ne.symm hk]

lemma ring_normalizer (h : S08.L5_10d) {k : ℕ} (hk : 0 < k) :
    P161.ringTotal S03.f k ≠ 0 ∧ P161.ringTotal S03.f k ≠ ⊤ := by
  have := (h.1 k hk).1
  have he : (P161.ringTotal S03.f k)⁻¹ * P161.ringTotal S03.f k = 1 := by
    simpa only [P161.ringLaw_apply, indicator_univ, P161.ringTotal] using
      (measure_univ (μ := ringLaw S03.f k))
  constructor <;> intro hn <;> simp [hn] at he

lemma ring_bad_mass (h : S08.L5_10d) {k : ℕ} (hk : 0 < k)
    (B : Set (List ℕ)) {η : ℝ≥0∞} (hb : ringLaw S03.f k B ≤ η) :
    (∑' r, B.indicator (ringMass S03.f k) r) ≤ η * P161.ringTotal S03.f k := by
  have hn := ring_normalizer h hk
  rw [P161.ringLaw_apply] at hb
  have hh : ((P161.ringTotal S03.f k)⁻¹ *
      ∑' r, B.indicator (ringMass S03.f k) r) * P161.ringTotal S03.f k ≤
      η * P161.ringTotal S03.f k := by gcongr
  simpa only [mul_right_comm, ENNReal.inv_mul_cancel hn.1 hn.2, one_mul] using hh

lemma fixed_ring_bound (h : S08.L5_10d) {k : ℕ} (hk : 0 < k)
    (B : Set (List ℕ)) {η : ℝ≥0∞} (hb : ringLaw S03.f k B ≤ η)
    (H : List ℕ → ℝ≥0∞) {A : ℝ≥0∞}
    (hH : ∀ r, r.length = k → H r = A * ringMass S03.f k r) :
    (∑' r, if r.length = k ∧ r ∈ B then H r else 0) ≤
      η * ∑' r, if r.length = k then H r else 0 := by
  have he : ∀ r, (if r.length = k then H r else 0) = A * ringMass S03.f k r := by
    intro r
    split_ifs with hr
    · exact hH r hr
    · simp [ringMass, hr]
  have heB : ∀ r, (if r.length = k ∧ r ∈ B then H r else 0) =
      A * B.indicator (ringMass S03.f k) r := by
    intro r
    by_cases hr : r ∈ B
    · simpa only [hr, and_true, indicator_of_mem hr] using he r
    · simp [hr]
  rw [tsum_congr he, tsum_congr heB, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  calc A * ∑' r, B.indicator (ringMass S03.f k) r ≤
      A * (η * P161.ringTotal S03.f k) := by gcongr; exact ring_bad_mass h hk B hb
    _ = _ := by unfold P161.ringTotal; ring

#print axioms word_face_factor
#print axioms fixed_ring_bound
end CriticalFK.P163
