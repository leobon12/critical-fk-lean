import CriticalFK.P480Core

/-! P1713: the first steps `v` of the exploration of one disk together with its survivor, driven by independent coins;
averaged over the critical disk this is the mass of the word times the critical law of the survivor. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1713
open S48 F14 P480

/-- The probability that the disk `D` has the first steps `v` and then the survivor `C`. -/
def tape : S08.SideLengths → S08.Filling → List Step → S08.Filling → ℝ≥0∞
  | _, D, [], C => if D = C then 1 else 0
  | b, D, a :: v, C => match S08.lengthStep b a with
    | none => 0
    | some c => (volume : Measure unitInterval) (fitSet a) *
        ∑' A : S08.Filling, ∑' E : S08.Filling, if FAttach D a A E then tape c E v C else 0

theorem tape_cons {b c : S08.SideLengths} {D A E : S08.Filling} {a : Step} (hc : S08.lengthStep b a = some c)
    (h : FAttach D a A E) (v C) :
    (volume : Measure unitInterval) (fitSet a) * tape c E v C ≤ tape b D (a :: v) C := by
  simp only [tape, hc]
  gcongr
  refine le_trans ?_ (ENNReal.le_tsum A)
  refine le_trans ?_ (ENNReal.le_tsum E)
  rw [ite_eq_left h]

/-- The perimeter after the word. -/
def endPer (b : S08.SideLengths) (v : List Step) : ℕ := ((S08.runLengths b v).getD ⟨0, 0⟩).perimeter

theorem step_average {b c : S08.SideLengths} {a : Step} (hc : S08.lengthStep b a = some c) (A E : S08.Filling)
    (t : ℝ≥0∞) :
    ∑' D, crit b.perimeter {D} * (volume (fitSet a) * if FAttach D a A E then t else 0) ≤
      S08.peelStepMass b a * (crit a.child {A} * (crit c.perimeter {E} * t)) := by
  by_cases h : ∃ D : S08.Filling, D.1 = b.perimeter ∧ FAttach D a A E
  · obtain ⟨D, hD, hA⟩ := h
    rw [tsum_eq_single D]
    · rw [ite_eq_left hA, ← mul_assoc, step_atom hD hc hA]
      exact le_of_eq (by ring)
    · intro D' hne
      by_cases hD' : D'.1 = b.perimeter
      · rw [ite_eq_right fun h => hne (h.source_unique (hD'.trans hD.symm) hA), mul_zero, mul_zero]
      · rw [crit_other hD', zero_mul]
  · refine le_trans (le_of_eq ?_) bot_le
    refine ENNReal.tsum_eq_zero.2 fun D => ?_
    by_cases hD : D.1 = b.perimeter
    · rw [ite_eq_right fun hA => h ⟨D, hD, hA⟩, mul_zero, mul_zero]
    · rw [crit_other hD, zero_mul]

theorem tape_average (v : List Step) : ∀ (b : S08.SideLengths) (C : S08.Filling),
    ∑' D, crit b.perimeter {D} * tape b D v C ≤ S08.peelWordMass b v * crit (endPer b v) {C} := by
  induction v with
  | nil =>
    intro b C
    rw [tsum_eq_single C fun D h => by rw [tape, ite_eq_right h, mul_zero]]
    simp [tape, S08.peelWordMass, endPer, S08.runLengths]
  | cons a v ih =>
    intro b C
    cases hc : S08.lengthStep b a with
    | none => simp [tape, hc]
    | some c =>
      have he : endPer b (a :: v) = endPer c v := by simp [endPer, S08.runLengths, hc]
      rw [he, S08.peelWordMass, hc]
      simp only [tape, hc]
      calc
        _ = ∑' D, ∑' A, ∑' E, crit b.perimeter {D} * (volume (fitSet a) *
              if FAttach D a A E then tape c E v C else 0) := by
          simp only [ENNReal.tsum_mul_left]
        _ = ∑' A, ∑' E, ∑' D, crit b.perimeter {D} * (volume (fitSet a) *
              if FAttach D a A E then tape c E v C else 0) := by
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun A => ENNReal.tsum_comm
        _ ≤ ∑' A, ∑' E, S08.peelStepMass b a * (crit a.child {A} * (crit c.perimeter {E} * tape c E v C)) :=
          ENNReal.tsum_le_tsum fun A => ENNReal.tsum_le_tsum fun E => step_average hc A E _
        _ = S08.peelStepMass b a * ((∑' A, crit a.child {A}) * ∑' E, crit c.perimeter {E} * tape c E v C) := by
          simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        _ ≤ S08.peelStepMass b a * (1 * (S08.peelWordMass c v * crit (endPer c v) {C})) := by
          rw [crit_sum]
          gcongr
          exact ih c C
        _ = _ := by rw [one_mul, mul_assoc]

/-- The words at which a stopping rule stops are prefix free, so that their masses sum to at most one. -/
theorem stop_sum (f : List Step → Option ℕ) (hf : ∀ w l, f w = some l → l ≤ w.length ∧
    ∀ w' : List Step, l ≤ w'.length → w'.take l = w.take l → f w' = some l) (b : S08.SideLengths) :
    ∑' v : List Step, (if f v = some v.length then S08.peelWordMass b v else 0) ≤ 1 := by
  let K : List Step → Set S08.PeelingSequence := fun v => if f v = some v.length then cyl v else ∅
  have hK : ∀ v, MeasurableSet (K v) := fun v => by
    simp only [K]; split_ifs
    · exact cyl_measurable v
    · exact .empty
  have key : ∀ {v v' : List Step} {s : S08.PeelingSequence}, f v = some v.length → s ∈ cyl v → s ∈ cyl v' →
      v.length ≤ v'.length → f v' = some v'.length → v = v' := by
    intro v v' s h1 h2 h3 hl h4
    have ht : v'.take v.length = v := by
      refine List.ext_getElem (by simpa using hl) fun i hi hi' => ?_
      have e1 := h2 ⟨i, hi'⟩
      have e2 := h3 ⟨i, by omega⟩
      rw [List.getElem_take]
      exact Option.some.inj (e2.symm.trans e1)
    have h5 := (hf v _ h1).2 v' hl (by rw [ht, List.take_length])
    have h6 : v.length = v'.length := Option.some.inj (h5.symm.trans h4)
    rw [h6, List.take_length] at ht
    exact ht.symm
  have hd : Pairwise (Function.onFun Disjoint K) := by
    intro v v' hne
    refine Set.disjoint_left.2 fun s h1 h2 => hne ?_
    simp only [K] at h1 h2
    split_ifs at h1 h2 with h3 h4
    · rcases le_total v.length v'.length with h | h
      · exact key h3 h1 h2 h h4
      · exact (key h4 h2 h1 h h3).symm
    all_goals simp_all
  calc _ = ∑' v, S08.peelingSequenceLaw b (K v) := tsum_congr fun v => by
        simp only [K]; split_ifs
        · exact (cyl_mass b v).symm
        · exact measure_empty.symm
    _ = S08.peelingSequenceLaw b (⋃ v, K v) := (measure_iUnion hd hK).symm
    _ ≤ 1 := prob_le_one

end CriticalFK.P1713
