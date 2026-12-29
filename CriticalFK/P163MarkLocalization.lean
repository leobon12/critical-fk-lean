import CriticalFK.P163FiniteMarks
import CriticalFK.P163Endpoint
import CriticalFK.P162Reference

/-! A finite-word ring estimate after the exact likelihood change of law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

abbrev sizeWindow (P a d : ℝ) (k : ℕ) : Prop :=
  ((k : ℝ) - 2) / P ∈ Ioo a d

abbrev ringBad (ε : ℝ) (k : ℕ) : Set (List ℕ) :=
  {r | |(r.sum : ℝ) / k - 1| > ε ∨ RingDiscrepancy r ε}

abbrev endpointBox (P δ M : ℝ) (b : SideLengths) (r : List RawMove) : Prop :=
  ∃ e, runLengths b (r.map moveStep) = some e ∧
    (e.left : ℝ) / P ∈ Icc δ M ∧ (e.right : ℝ) / P ∈ Icc δ M

lemma sizeWindow_positive {P a d : ℝ} (hP : 0 < P) (ha : 0 < a) {k : ℕ}
    (hk : sizeWindow P a d k) : 0 < k := by
  have hp := (lt_div_iff₀ hP).mp (ha.trans hk.1)
  norm_num at hp
  omega

lemma faceTest_window {P a d : ℝ} (hP : 0 < P) (ha : 0 < a) (s : Step) :
    faceTest (sizeWindow P a d) (fun _ => univ) s ↔
      (s.increment : ℝ) / P ∈ Ioo a d := by
  cases s with
  | bridge c j =>
    change False ↔ ((-(j : ℤ) - 2 : ℤ) : ℝ) / P ∈ Ioo a d
    constructor
    · exact False.elim
    · intro hh
      have hx := (lt_div_iff₀ hP).mp (ha.trans hh.1)
      push_cast at hx
      linarith [Nat.cast_nonneg (α := ℝ) j]
  | face c r => simp [faceTest, sizeWindow, Step.increment]

lemma finite_mark_increment_bound (h : S08.L5_10d) {P a d : ℝ}
    (hP : 0 < P) (ha : 0 < a) (b : SideLengths) (n : ℕ) (i : Fin n)
    (A : List RawMove → Prop) {ε : ℝ} {η : ℝ≥0∞}
    (hB : ∀ k, sizeWindow P a d k → ringLaw S03.f k (ringBad ε k) ≤ η) :
    peelWordLaw b n {w | A ((List.ofFn w).map forgetStep) ∧
      faceTest (sizeWindow P a d) (ringBad ε) (w i)} ≤
      η * peelingIncrementLaw b n {w | A (List.ofFn w) ∧ (w i).2 / P ∈ Ioo a d} := by
  have := countable_step
  have hm : Measurable (fun w : Fin n → Step => fun j => forgetStep (w j)) :=
    measurable_of_countable _
  rw [peelingIncrementLaw, Measure.map_apply hm MeasurableSet.of_discrete]
  have hh := peelWord_ring_bound h b n i A (sizeWindow P a d) (ringBad ε)
    (fun _ => sizeWindow_positive hP ha) hB
  simpa only [wordTest_ofFn, faceTest_window hP ha, Set.preimage_setOf_eq, List.map_ofFn,
    forgetStep, Function.comp_def] using hh

lemma increment_endpoint_bound (h1 : S08.E5_1) (P δ M C : ℝ) (b : SideLengths)
    (hc : ∀ e : SideLengths, (e.left : ℝ) / P ∈ Icc δ M →
      (e.right : ℝ) / P ∈ Icc δ M → S03.f e.perimeter / S03.f b.perimeter ≤ C)
    (n : ℕ) (i : Fin n) (A : Set RawMove) :
    peelingIncrementLaw b n {w | endpointBox P δ M b (List.ofFn w) ∧ w i ∈ A} ≤
      ENNReal.ofReal C * rawMoveLaw S03.cStar S03.f S03.gTilde A := by
  have := P162.rawMove_probability h1
  have hm : MeasurableSet {w : Fin n → RawMove |
      endpointBox P δ M b (List.ofFn w) ∧ w i ∈ A} := .of_discrete
  rw [h1.2.2.2.2.2.1, weightedWordLaw, withDensity_apply _ hm]
  calc
    _ ≤ (∫⁻ _ in {w : Fin n → RawMove |
        endpointBox P δ M b (List.ofFn w) ∧ w i ∈ A}, ENNReal.ofReal C
          ∂(rawWordLaw S03.cStar S03.f S03.gTilde n)) := by
      apply setLIntegral_mono' hm
      rintro w ⟨⟨e, he, hl, hr⟩, -⟩
      change wordEndpoint b w = some e at he
      simpa only [wordLikelihood, he] using ENNReal.ofReal_le_ofReal (hc e hl hr)
    _ ≤ ENNReal.ofReal C * rawWordLaw S03.cStar S03.f S03.gTilde n {w | w i ∈ A} := by
      simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      gcongr
      exact fun hw => hw.2
    _ = _ := by
      congr 1
      have he := (measurePreserving_eval
        (μ := fun _ : Fin n => rawMoveLaw S03.cStar S03.f S03.gTilde) i).map_eq
      rw [← he, Measure.map_apply (measurable_pi_apply i) MeasurableSet.of_discrete]
      rfl

theorem localized_mark_bound (h1 : S08.E5_1) (h2 : S08.L5_10d)
    {P a d : ℝ} (hP : 0 < P) (ha : 0 < a) (δ M C : ℝ) (b : SideLengths)
    (hc : ∀ e : SideLengths, (e.left : ℝ) / P ∈ Icc δ M →
      (e.right : ℝ) / P ∈ Icc δ M → S03.f e.perimeter / S03.f b.perimeter ≤ C)
    (n : ℕ) (i : Fin n) {ε : ℝ} {η : ℝ≥0∞}
    (hB : ∀ k, sizeWindow P a d k → ringLaw S03.f k (ringBad ε k) ≤ η) :
    peelWordLaw b n {w | endpointBox P δ M b ((List.ofFn w).map forgetStep) ∧
      faceTest (sizeWindow P a d) (ringBad ε) (w i)} ≤
      η * (ENNReal.ofReal C * rawMoveLaw S03.cStar S03.f S03.gTilde
        {x | (x.2 : ℝ) / P ∈ Ioo a d}) := by
  refine (finite_mark_increment_bound h2 hP ha b n i _ hB).trans ?_
  gcongr
  simpa only [mem_setOf_eq] using
    increment_endpoint_bound h1 P δ M C b hc n i {x | (x.2 : ℝ) / P ∈ Ioo a d}

#print axioms localized_mark_bound
end CriticalFK.P163
