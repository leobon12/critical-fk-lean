import CriticalFK.P578Inner
import CriticalFK.P161

/-! The ordinary mass of one record, as an integral over the main samples. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

instance below_probability (n : ℕ) : IsProbabilityMeasure (uniformBelow n) := by
  unfold uniformBelow
  split_ifs with h
  · infer_instance
  · exact ⟨by
      rw [S20.uniformOn, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
      simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast h) (ENNReal.natCast_ne_top _)⟩

instance raw_probability : IsProbabilityMeasure (S08.rawMoveLaw S03.cStar S03.f S03.gTilde) := by
  constructor
  rw [S08.rawMoveLaw, Measure.sum_apply _ MeasurableSet.univ]
  simpa using (P161.E5_1_of P73.E3_3_of).2.2.1

instance word_probability (n : ℕ) :
    IsProbabilityMeasure (S08.rawWordLaw S03.cStar S03.f S03.gTilde n) := by
  unfold S08.rawWordLaw; infer_instance

instance inner_probability (e : PassageCase) (r : ℝ) (y : TargetedSample) :
    IsProbabilityMeasure (targetedInner e r y) := by
  constructor
  unfold targetedInner
  dsimp only
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ,
    measure_univ]

/-- Every sample of the inner stage has the main fields of `y`. -/
theorem inner_all {e : PassageCase} {r : ℝ} {y : TargetedSample} {S : Set TargetedSample}
    (h : ∀ y' : TargetedSample, y'.main = y.main → y'.coins = y.coins → y'.target = y.target →
      y'.base = y.base → y' ∈ S) : targetedInner e r y S = 1 := by
  have : S = univ ∩ S := (univ_inter S).symm
  unfold targetedInner
  dsimp only
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  convert measure_univ (μ := _)
  · ext w; simp only [mem_preimage, mem_univ, iff_true]; exact h _ rfl rfl rfl rfl
  · infer_instance

theorem inner_ge {e : PassageCase} {r P : ℝ} {R : PassageRecord} {y : TargetedSample}
    {y₀ d₀ d₁ : ℤ} {S : Set TargetedSample}
    (h : ∀ y' : TargetedSample, y'.main = y.main → y'.coins = y.coins → y'.target = y.target →
      y'.base = y.base → InnerSeen e r P R y₀ d₀ d₁ (y.offspring e r) y'.source y'.innerTarget
        y'.innerCoins → y' ∈ S) :
    innerProb e r P R y₀ d₀ d₁ (y.offspring e r) ≤ targetedInner e r y S := by
  unfold targetedInner innerProb
  dsimp only
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  set J := y.offspring e r
  set c := Measure.pi fun _ : Fin (S03.diskLoops J.2) => coinLaw
  set w := S08.rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget J.1)
  have h1 : ∀ s x : ℕ, coinTape J.2 {c | InnerSeen e r P R y₀ d₀ d₁ J s (x+1) c} =
      (c.prod w) {q | InnerSeen e r P R y₀ d₀ d₁ J s (x+1) (List.ofFn q.1)} := by
    intro s x
    have : {q : (Fin (S03.diskLoops J.2) → Bool) × (Fin (F14.segmentBudget J.1) → S08.RawMove) |
        InnerSeen e r P R y₀ d₀ d₁ J s (x+1) (List.ofFn q.1)} =
        {b | InnerSeen e r P R y₀ d₀ d₁ J s (x+1) (List.ofFn b)} ×ˢ univ := by
      ext q; simp
    rw [this, Measure.prod_prod, measure_univ, mul_one, coinTape,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    rfl
  simp_rw [h1]
  rw [← lintegral_prod (fun a : ℕ × ℕ => (c.prod w)
    {q | InnerSeen e r P R y₀ d₀ d₁ J a.1 (a.2+1) (List.ofFn q.1)})
      (measurable_of_countable _).aemeasurable]
  rw [Measure.prod_apply (MeasurableSet.of_discrete)]
  refine lintegral_mono fun a => measure_mono fun q hq => ?_
  exact h _ rfl rfl rfl rfl hq

theorem records_eq (e : PassageCase) (δ : TargetedDesign) (r P : ℝ) (R : PassageRecord) :
    targetedRecords e δ r P {R} =
      ∫⁻ y, targetedInner e r y {y | Shows e r P R y} ∂targetedMain δ r P := by
  unfold targetedRecords targetedLaw
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    Measure.restrict_apply MeasurableSet.of_discrete,
    Measure.bind_apply MeasurableSet.of_discrete (measurable_of_countable _).aemeasurable]
  refine lintegral_congr fun y => congrArg _ ?_
  ext y'; exact and_comm

end CriticalFK.P578
