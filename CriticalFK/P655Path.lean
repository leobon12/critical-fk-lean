import CriticalFK.P655Late

/-! P655: `S48.PathNearLate` along a measurable random path is an event up to null sets. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P655
open S07 S48 P484

theorem null_step_with {ε : ℝ} {dt : ℝ≥0} {p : ℕ → ℝ × ℝ} (hε : 0 < ε) (hd : 0 < dt) (C : ℝ≥0 → Prop) (N : ℕ)
    (h1 : ∀ y, C y → N ≤ ⌊y / dt⌋₊) (h2 : ∀ y, (N : ℝ≥0) * dt < y → C y) (μ : Measure CornerPath) [SFinite μ] :
    NullMeasurableSet {v | ∃ h : ℝ≥0, (h : ℝ≥0∞) < v.1 ∧ v.1.toReal - h < ε ∧ perimeter v h < ε ∧
      ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t ≤ h, |(l t : ℝ) - t| < ε ∧ dist (p ⌊l t / dt⌋₊) (v.2.val t) < ε) ∧ C (l h)} μ := by
  have e : {v : CornerPath | ∃ h : ℝ≥0, (h : ℝ≥0∞) < v.1 ∧ v.1.toReal - h < ε ∧ perimeter v h < ε ∧
      ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t ≤ h, |(l t : ℝ) - t| < ε ∧ dist (p ⌊l t / dt⌋₊) (v.2.val t) < ε) ∧ C (l h)} =
      ⋃ (M : ℕ) (_ : N ≤ M) (c : ℕ →₀ ℕ) (n : ℕ), {v | FiniteNear ε dt p M c n v} := by
    ext v
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨h, a1, a2, a3, l, a4, a5⟩
      exact finite_of_stepLate hd ⟨h, a1, a2, a3, l, a4, h1 _ a5⟩
    · rintro ⟨M, hM, c, n, H⟩
      obtain ⟨h, a1, a2, a3, l, a4, a5⟩ := stepLate_of_finite hε hd hM H
      exact ⟨h, a1, a2, a3, l, a4, h2 _ a5⟩
  rw [e]
  exact .iUnion fun M => .iUnion fun _ => .iUnion fun c => .iUnion fun n => null_finiteNear M c n

theorem step_pos {d : ℝ≥0} (hd : 0 < d) (x : ℕ → EuclideanSpace ℝ (Fin 2)) : ∃ p : ℕ → ℝ × ℝ,
    ∀ t, S08.vectorEval (GMCTilings.stepPath d x) t = p ⌊t / d⌋₊ := by
  unfold GMCTilings.stepPath
  rw [dite_eq_left hd]
  exact ⟨fun n => (x n 0, x n 1), fun t => rfl⟩

theorem null_pathNearLate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {V : Ω → CornerPath}
    (hV : Measurable V) {ε : ℝ} (hε : 0 < ε) (k : ℕ) (b : S08.SideLengths) (w : List F14.Step) :
    NullMeasurableSet {ω | PathNearLate ε k b w (V ω)} μ := by
  refine NullMeasurableSet.inter ?_ (measurableSet_lt (measurable_const.sub
    ((measurable_fst.comp hV).ennreal_toReal)).abs measurable_const).nullMeasurableSet
  let S : Set ℕ := {i | ∃ c, S08.runLengths b (w.take i) = some c ∧ ¬ (c.perimeter : ℝ) < ε * k}
  let C : ℝ≥0 → Prop := fun y => ∀ (i : ℕ) c, (y : ℝ) * F05.peelingTime k ≤ i → S08.runLengths b (w.take i) = some c →
    (c.perimeter : ℝ) < ε * k
  have hC : ∀ y, C y ↔ ∀ i ∈ S, (i : ℝ) < y * F05.peelingTime k := fun y =>
    ⟨fun h i ⟨c, h1, h2⟩ => not_le.1 fun h3 => h2 (h i c h3 h1), fun h i c h1 h2 => by
      by_contra h3; exact absurd (h i ⟨c, h2, h3⟩) (not_lt.2 h1)⟩
  suffices H : NullMeasurableSet {v : CornerPath | ∃ h : ℝ≥0, (h : ℝ≥0∞) < v.1 ∧ v.1.toReal - h < ε ∧ perimeter v h < ε ∧
      ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t ≤ h, |(l t : ℝ) - t| < ε ∧
        dist (S08.vectorEval (S08.sequencePath k b (asSequence w)) (l t)) (v.2.val t) < ε) ∧ C (l h)} (μ.map V) from
    H.preimage ⟨hV, Measure.AbsolutelyContinuous.rfl⟩
  rcases le_or_gt (F05.peelingTime k) 0 with h0 | h0
  · -- no clock: the late clause does not see the time
    obtain ⟨dt, p, hd, hp⟩ : ∃ (dt : ℝ≥0) (p : ℕ → ℝ × ℝ), 0 < dt ∧
      ∀ t, S08.vectorEval (S08.sequencePath k b (asSequence w)) t = p ⌊t / dt⌋₊ := step_form _ _
    by_cases hS : S = ∅
    · have hC' : ∀ y, C y := fun y => (hC y).2 fun i hi => by rw [hS] at hi; exact hi.elim
      simp only [hp]
      exact null_step_with hε hd C 0 (fun _ _ => Nat.zero_le _) (fun y _ => hC' y) _
    · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hS
      have hC' : ∀ y, ¬ C y := fun y h => by
        have h1 := (hC y).1 h i hi
        have h2 : (y : ℝ) * F05.peelingTime k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos y.2 h0
        have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        linarith
      simp only [hC', and_false, exists_false, ofPred_false]
      exact .empty
  · let dt : ℝ≥0 := Real.toNNReal (1 / F05.peelingTime k)
    have hd : 0 < dt := Real.toNNReal_pos.2 (by positivity)
    have hdt : (dt : ℝ) = 1 / F05.peelingTime k := Real.coe_toNNReal _ (by positivity)
    obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ × ℝ, ∀ t, S08.vectorEval (S08.sequencePath k b (asSequence w)) t = p ⌊t / dt⌋₊ := step_pos hd _
    have hlt : ∀ (i : ℕ) (y : ℝ≥0), (i : ℝ) < y * F05.peelingTime k ↔ (i : ℝ≥0) * dt < y := fun i y => by
      rw [← NNReal.coe_lt_coe, NNReal.coe_mul, hdt, NNReal.coe_natCast, mul_one_div, div_lt_iff₀ h0]
    simp only [hp]
    by_cases hb : BddAbove S
    · obtain ⟨N, h1, h2⟩ : ∃ N, (∀ y, C y → N ≤ ⌊y / dt⌋₊) ∧ ∀ y, (N : ℝ≥0) * dt < y → C y := by
        rcases S.eq_empty_or_nonempty with hS | hS
        · exact ⟨0, fun _ _ => Nat.zero_le _, fun y _ => (hC y).2 fun i hi => by rw [hS] at hi; exact hi.elim⟩
        · refine ⟨sSup S, fun y h => ?_, fun y h => (hC y).2 fun i hi => (hlt i y).2 ?_⟩
          · have := (hlt _ _).1 ((hC y).1 h _ (Nat.sSup_mem hS hb))
            exact Nat.le_floor ((le_div_iff₀ hd).2 this.le)
          · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast le_csSup hb hi) zero_le) h
      exact null_step_with hε hd C N h1 h2 _
    · have hC' : ∀ y, ¬ C y := fun y h => hb ⟨⌈(y : ℝ) * F05.peelingTime k⌉₊, fun i hi => by
        exact_mod_cast ((hC y).1 h i hi).le.trans (Nat.le_ceil _)⟩
      simp only [hC', and_false, exists_false, ofPred_false]
      exact .empty

end CriticalFK.P655
#print axioms CriticalFK.P655.null_pathNearLate
