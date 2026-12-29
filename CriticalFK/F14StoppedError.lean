import CriticalFK.F14StoppedPointed

namespace CriticalFK.F14
open scoped ENNReal

lemma oneStep_retained_pointed_le (s : ℕ) (hs : 0 < s) :
    (∑' a, oneStepMass s a * vertexPotential (a.next s)) ≤ vertexPotential s := by
  rw [← vertexPotential_harmonic s hs]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (le_add_left le_rfl) zero_le

lemma oneStep_add_retained (s : ℕ) (A B W : ℕ → ℝ≥0∞) (C : ℝ≥0∞) :
    (∑' a, oneStepMass s a * (A a.child + (B (a.next s) + C * W (a.next s)))) =
      (∑' a, oneStepMass s a * (A a.child + B (a.next s))) +
        C * (∑' a, oneStepMass s a * W (a.next s)) := by
  have he (a : Step) : oneStepMass s a * (A a.child + (B (a.next s) + C * W (a.next s))) =
      oneStepMass s a * (A a.child + B (a.next s)) + C * (oneStepMass s a * W (a.next s)) := by ring
  simp_rw [he, ENNReal.tsum_add, ENNReal.tsum_mul_left]

lemma segmentChildMoment_error_upper (p : ℕ) (A : ℕ → ℝ≥0∞) (δ : ℝ≥0∞)
    (hstep : ∀ s, InBand p s → 0 < s →
      (∑' a, oneStepMass s a * (A a.child + A (a.next s))) ≤ A s + δ * vertexPotential s)
    (t s : ℕ) :
    segmentChildMoment p t s A ≤ A s + (t : ℝ≥0∞) * δ * vertexPotential s := by
  induction t generalizing s with
  | zero => simp [segmentChildMoment_zero partition_finite]
  | succ t ih =>
    rw [segmentChildMoment_succ partition_finite]
    split_ifs with hs
    · calc
        _ ≤ ∑' a, oneStepMass s a *
            (A a.child + (A (a.next s) + (t : ℝ≥0∞) * δ * vertexPotential (a.next s))) :=
          ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (add_le_add le_rfl (ih _)) zero_le
        _ = (∑' a, oneStepMass s a * (A a.child + A (a.next s))) +
            (t : ℝ≥0∞) * δ * (∑' a, oneStepMass s a * vertexPotential (a.next s)) := by
          exact oneStep_add_retained s A A vertexPotential ((t : ℝ≥0∞) * δ)
        _ ≤ (A s + δ * vertexPotential s) + (t : ℝ≥0∞) * δ * vertexPotential s :=
          add_le_add (hstep s hs.1 hs.2)
            (mul_le_mul_of_nonneg_left (oneStep_retained_pointed_le s hs.2) zero_le)
        _ = _ := by push_cast; ring
    · exact le_add_right le_rfl

lemma segmentChildMoment_error_lower (p : ℕ) (A : ℕ → ℝ≥0∞) (δ : ℝ≥0∞)
    (hstep : ∀ s, InBand p s → 0 < s →
      A s ≤ (∑' a, oneStepMass s a * (A a.child + A (a.next s))) + δ * vertexPotential s)
    (t s : ℕ) :
    A s ≤ segmentChildMoment p t s A + (t : ℝ≥0∞) * δ * vertexPotential s := by
  induction t generalizing s with
  | zero => simp [segmentChildMoment_zero partition_finite]
  | succ t ih =>
    rw [segmentChildMoment_succ partition_finite]
    split_ifs with hs
    · calc
        _ ≤ (∑' a, oneStepMass s a * (A a.child + A (a.next s))) + δ * vertexPotential s :=
          hstep s hs.1 hs.2
        _ ≤ (∑' a, oneStepMass s a *
            (A a.child + (segmentChildMoment p t (a.next s) A +
              (t : ℝ≥0∞) * δ * vertexPotential (a.next s)))) + δ * vertexPotential s := by
          apply add_le_add_left
          exact ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (add_le_add le_rfl (ih _)) zero_le
        _ = ((∑' a, oneStepMass s a * (A a.child + segmentChildMoment p t (a.next s) A)) +
            (t : ℝ≥0∞) * δ * (∑' a, oneStepMass s a * vertexPotential (a.next s))) +
              δ * vertexPotential s := by
          exact congrArg (fun x => x + δ * vertexPotential s)
            (oneStep_add_retained s A (fun q => segmentChildMoment p t q A) vertexPotential
              ((t : ℝ≥0∞) * δ))
        _ ≤ ((∑' a, oneStepMass s a * (A a.child + segmentChildMoment p t (a.next s) A)) +
            (t : ℝ≥0∞) * δ * vertexPotential s) + δ * vertexPotential s := by
          exact add_le_add_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (oneStep_retained_pointed_le s hs.2) zero_le)) _
        _ = _ := by push_cast; ring
    · exact le_add_right le_rfl

end CriticalFK.F14
